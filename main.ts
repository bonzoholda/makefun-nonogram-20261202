// Nonogram solver: exact DP line solving + constraint propagation +
// probing + placement-branching depth-first search, under a deterministic
// work budget (counted in line solves, never the wall clock, so two
// executions write identical bytes).
//
// Strategy per puzzle:
//  1. Propagate line solving to a fixed point.
//  2. Probe: try every unknown cell both ways; a value that contradicts is
//     ruled out, and cells both trials agree on are set. This collapses
//     puzzles that are nearly determined (the common medium case).
//  3. Depth-first search: branch on the line with the fewest unknown cells;
//     if it has few consistent placements, try each placement in turn,
//     otherwise branch on a single cell of that line. Each branch is
//     followed by propagation.
//  4. A puzzle that exhausts its work budget is answered with its best
//     partial grid (unknowns written empty) — a validly formatted answer
//     worth 0 for that instance, so the rest of the set is still banked.
// Every solved grid is verified against all row and column clues before
// it is written.
//
// Usage: node main.ts (reads $MAKEFUN_INPUT_DIR or /input, writes
// $MAKEFUN_OUTPUT_DIR or /output; one solution.txt per instance id.)
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- solver
class Solver {
  constructor(puzzle, budget) {
    this.p = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.globalBudget = budget; // total work allowed for this puzzle
    this.budget = budget; // work cap for the current attempt
    this.work = 0; // line solves spent
    this.nodes = 0; // search nodes visited in this attempt
    this.nodeLimit = Infinity;
    this.rng = null; // null = fixed value order; else randomized (restarts)
    this.rngState = 0;
    this.out = false; // attempt budget exhausted
    const maxL = Math.max(this.W, this.H);
    const maxK = Math.max(
      0,
      ...puzzle.rows.map((c) => c.length),
      ...puzzle.cols.map((c) => c.length),
    );
    // Scratch buffers, reused by every DP call (no allocation in the loop).
    this.scr = {
      e: new Int32Array(maxL + 1),
      f: new Int32Array(maxL + 1),
      fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
      bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
      canEmpty: new Uint8Array(maxL),
      fillMark: new Int32Array(maxL + 1),
      cnt: new Float64Array((maxK + 1) * (maxL + 1)),
    };
    this.rowBuf = new Int8Array(this.W);
    this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.colOut = new Int8Array(this.H);
  }

  // Exact line solve: writes every cell all consistent placements agree on
  // into `out` (UNKNOWN where placements disagree). False on contradiction.
  solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const { e: emptyBefore, f: filledBefore, fwd, bwd, canEmpty, fillMark } = this.scr;
    const W1 = L + 1;
    const W2 = L + 2;
    // The DP reads boundary entries (fwd[j*W1+0], bwd[j*W2+L]) that the
    // loops below never write, so the scratch must start zeroed every call.
    emptyBefore[0] = 0;
    filledBefore[0] = 0;
    fwd.fill(0, 0, (k + 1) * W1);
    bwd.fill(0, 0, (k + 1) * W2);
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 1; i <= L; i++) {
        let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
        }
        fwd[j * W1 + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        }
        bwd[j * W2 + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) {
      canEmpty[c] = 0;
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let c = 0; c <= L; c++) fillMark[c] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Number of placements of `clue` consistent with `line` (capped).
  countPlacements(line, clue) {
    const CAP = 1000000000;
    const L = line.length;
    const k = clue.length;
    const { e: emptyBefore, f: filledBefore, cnt } = this.scr;
    const W = L + 1;
    // Boundary entries cnt[j*W+0] are read but never written below.
    emptyBefore[0] = 0;
    filledBefore[0] = 0;
    cnt.fill(0, 0, (k + 1) * W);
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
    for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 1; i <= L; i++) {
        let v = 0;
        if (line[i - 1] !== FILLED) v += cnt[j * W + i - 1];
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) v += cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[(j - 1) * W + s - 1];
        }
        cnt[j * W + i] = v > CAP ? CAP : v;
      }
    }
    return cnt[k * W + L];
  }

  // All placements of `clue` consistent with `line`, each as an array of
  // block starts. Null when there are more than `cap` of them.
  enumeratePlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const emptyBefore = new Int32Array(L + 1);
    const filledBefore = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const filledIn = (a, b) => filledBefore[b] - filledBefore[a] > 0;
    const minSuffix = new Array(k + 1).fill(0);
    for (let j = k - 1; j >= 0; j--) minSuffix[j] = minSuffix[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
    const res = [];
    const starts = new Array(k);
    const rec = (j, pos) => {
      if (res.length >= cap) return;
      if (j === k) {
        if (!filledIn(pos, L)) res.push(starts.slice());
        return;
      }
      const len = clue[j];
      for (let s = pos; s + len + minSuffix[j + 1] <= L; s++) {
        if (filledIn(pos, s)) break;
        if (!noEmpty(s, s + len)) continue;
        if (s + len < L && line[s + len] === FILLED) continue;
        starts[j] = s;
        rec(j + 1, s + len + 1);
        if (res.length >= cap) return;
      }
    };
    rec(0, 0);
    return res.length >= cap ? null : res;
  }

  // Propagate to a fixed point on `grid` (in place). `initRows`/`initCols`
  // optionally restrict the first pass to dirty lines (trial propagation).
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(grid, initRows = null, initCols = null) {
    const { p, W, H } = this;
    const rowDirty = initRows ?? new Uint8Array(H).fill(1);
    const colDirty = initCols ?? new Uint8Array(W).fill(1);
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) {
          this.out = true;
          return 'stuck';
        }
        if (!this.solveLine(this.rowBuf, p.rows[y], this.rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) {
          this.out = true;
          return 'stuck';
        }
        if (!this.solveLine(this.colBuf, p.cols[x], this.colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const { p, W, H } = this;
    const clueOf = (cells, n) => {
      const out = [];
      let run = 0;
      for (let i = 0; i < n; i++) {
        if (cells[i] === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      if (!same(clueOf(grid.subarray(y * W, (y + 1) * W), W), p.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      const col = new Int8Array(H);
      for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
      if (!same(clueOf(col, H), p.cols[x])) return false;
    }
    return true;
  }

  // One trial: set `cell` to `value` on a copy and propagate from its
  // row/column only. Returns {grid, status}.
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const status = this.propagate(g, dr, dc);
    return { grid: g, status };
  }

  // Probing: try every unknown cell both ways; rule out values that
  // contradict and set cells both trials agree on. Repeats until a full
  // pass moves nothing. Mutates `grid`. Returns 'solved' | 'stuck' |
  // 'contradiction' (budget exhaustion returns 'stuck').
  probe(grid) {
    let r = this.propagate(grid);
    if (r !== 'stuck' || this.out) return r;
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (this.out) return 'stuck';
        if (grid[cell] !== UNKNOWN) continue;
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (this.out) return 'stuck';
        if (b.status === 'solved' && a.status === 'contradiction') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          changed = true;
        } else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            r = this.propagate(grid);
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  rowOf(grid, y) {
    return grid.subarray(y * this.W, (y + 1) * this.W);
  }

  colOf(grid, x) {
    const col = new Int8Array(this.H);
    for (let y = 0; y < this.H; y++) col[y] = grid[y * this.W + x];
    return col;
  }

  // Branching move for a stuck grid: the line with the fewest unknowns;
  // placement branch when it has few placements, else a single cell.
  chooseBranch(grid) {
    const { p, W, H } = this;
    let bestUnknown = Infinity;
    let best = null;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestUnknown) {
        bestUnknown = n;
        best = { kind: 'line', isRow: true, index: y, cell: first };
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestUnknown) {
        bestUnknown = n;
        best = { kind: 'line', isRow: false, index: x, cell: first };
      }
    }
    if (best) {
      const line = best.isRow ? this.rowOf(grid, best.index) : this.colOf(grid, best.index);
      const clue = best.isRow ? p.rows[best.index] : p.cols[best.index];
      const count = this.countPlacements(line, clue);
      if (count > 1 && count <= 512) {
        const placements = this.enumeratePlacements(line, clue, 512);
        if (placements !== null && placements.length > 0) {
          best.placements = placements;
          return best;
        }
      }
    }
    return { kind: 'cell', cell: best ? best.cell : -1 };
  }

  applyPlacement(grid, br, starts) {
    const { W, H } = this;
    const clue = br.isRow ? this.p.rows[br.index] : this.p.cols[br.index];
    if (br.isRow) {
      const y = br.index;
      for (let x = 0; x < W; x++) grid[y * W + x] = EMPTY;
      for (let j = 0; j < clue.length; j++) {
        for (let t = 0; t < clue[j]; t++) grid[y * W + starts[j] + t] = FILLED;
      }
    } else {
      const x = br.index;
      for (let y = 0; y < H; y++) grid[y * W + x] = EMPTY;
      for (let j = 0; j < clue.length; j++) {
        for (let t = 0; t < clue[j]; t++) grid[(starts[j] + t) * W + x] = FILLED;
      }
    }
  }

  // Depth-first search. Returns 'solved' | 'contradiction' | 'out'.
  // `doProbe` runs probing at this node (used at the root only: probing
  // deeper rarely pays once the root probe has stalled). The attempt ends
  // ('out') when the work budget or the node limit for this attempt runs
  // out; the caller may then restart from the probed grid.
  dfs(grid, doProbe) {
    if (this.out) return 'out';
    this.nodes++;
    if (this.nodes > this.nodeLimit) {
      this.out = true;
      return 'out';
    }
    const status = doProbe ? this.probe(grid) : this.propagate(grid);
    if (this.out) return 'out';
    if (status === 'contradiction') return 'contradiction';
    if (status === 'solved') return 'solved';
    const br = this.chooseBranch(grid);
    if (br.kind === 'line') {
      const placements = this.rng ? this.shuffled(br.placements) : br.placements;
      for (const starts of placements) {
        const g = grid.slice();
        this.applyPlacement(g, br, starts);
        const r = this.dfs(g, this.W * this.H < 2500);
        if (r === 'solved') {
          grid.set(g);
          return 'solved';
        }
        if (r === 'out') return 'out';
      }
      return 'contradiction';
    }
    const flip = this.rng ? this.rng() < 0.5 : false;
    const order = flip ? [EMPTY, FILLED] : [FILLED, EMPTY];
    for (const v of order) {
      const g = grid.slice();
      g[br.cell] = v;
      const r = this.dfs(g, this.W * this.H < 2500);
      if (r === 'solved') {
        grid.set(g);
        return 'solved';
      }
      if (r === 'out') return 'out';
    }
    return 'contradiction';
  }

  // Deterministic xorshift32 stream, seeded per attempt.
  rngNext() {
    let x = this.rngState;
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    this.rngState = x >>> 0;
    return (x >>> 0) / 4294967296;
  }

  shuffled(arr) {
    const a = arr.slice();
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(this.rngNext() * (i + 1));
      const t = a[i];
      a[i] = a[j];
      a[j] = t;
    }
    return a;
  }

  solve(seed) {
    const grid = new Int8Array(this.W * this.H);
    // Attempt 0: propagate + probe at the root, then fixed-order DFS.
    this.rng = null;
    this.nodeLimit = Infinity;
    this.nodes = 0;
    // Attempt 0: propagate + probe at the root, then DFS. Small/medium
    // puzzles get the whole budget in one continuous search (node probing
    // needs room); big puzzles get a short first attempt so the restarts
    // below still get work slices.
    const firstSlice = this.W * this.H < 2500 ? this.globalBudget : 40000;
    this.budget = Math.min(this.work + firstSlice, this.globalBudget);
    let r = this.dfs(grid, true);
    if (r === 'solved') return { grid, solved: true, work: this.work, out: false, nodes: this.nodes, attempts: 1 };
    if (this.work >= this.globalBudget) {
      return { grid, solved: false, work: this.work, out: true, nodes: this.nodes, attempts: 1 };
    }
    const base = grid.slice(); // probed grid: restart from here
    // Restarts: randomized value order (fixed seed per attempt), node
    // limits doubling, each with a fresh work slice.
    const schedule = [100, 200, 400, 800, 1600, 3200, 6400];
    let attempts = 1;
    for (let i = 0; i < schedule.length; i++) {
      if (this.work >= this.globalBudget) break;
      this.rngState = (seed ^ (0x9e3779b9 + (i + 1) * 0x85ebca6b)) >>> 0;
      this.rng = () => this.rngNext();
      this.nodeLimit = schedule[i];
      this.nodes = 0;
      this.out = false;
      this.budget = Math.min(this.work + 20000, this.globalBudget);
      const g = base.slice();
      r = this.dfs(g, false);
      attempts++;
      if (r === 'solved') {
        grid.set(g);
        return { grid, solved: true, work: this.work, out: false, nodes: this.nodes, attempts };
      }
    }
    return { grid: base, solved: false, work: this.work, out: this.work >= this.globalBudget, nodes: this.nodes, attempts };
  }
}

// ---------------------------------------------------------------- driver
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Work budget per puzzle, by size tier (calibrated on the practice set
// plus fresh generated sets): small puzzles solve in under 1k work;
// medium (40-50) puzzles need node probing and up to ~180k work; big
// (60-70) puzzles resist every method tried (propagation, probing,
// restarts), so they get a short attempt instead of a hopeless long burn.
// Capped by the remaining global budget across the set.
function puzzleBudget(cells, remainingGlobal) {
  const b = cells < 1000 ? 60000 : cells < 2500 ? 250000 : 60000;
  return Math.min(b, remainingGlobal);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_BUDGET = 1200000;
let globalLeft = GLOBAL_BUDGET;

const ids = readdirSync(I).sort().filter((id) => {
  try {
    return statSync(join(I, id)).isDirectory();
  } catch {
    return false;
  }
});
ids.forEach((id, seed) => {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cells = puzzle.width * puzzle.height;
  const budget = puzzleBudget(cells, globalLeft);
  const solver = new Solver(puzzle, budget);
  const { grid, work } = solver.solve(seed + 1);
  globalLeft -= Math.min(work, budget);
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    let line = '';
    for (let x = 0; x < puzzle.width; x++) {
      line += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    rows.push(line);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
});
