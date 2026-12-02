# Nonogram solver — make.fun `nonogram-solver-01-run-20261202`

A deterministic nonogram solver in a single file (`main.ts`, plain
JavaScript, no dependencies). It reads every `puzzle.txt` under
`$MAKEFUN_INPUT_DIR` (default `/input`) and writes one `solution.txt`
per instance under `$MAKEFUN_OUTPUT_DIR` (default `/output`).

## Approach

1. **Exact DP line solving.** Each row/column is solved exactly with a
   forward/backward dynamic program over its clue: every placement
   consistent with the current partial assignment is weighed, and cells
   all placements agree on are forced. Lines are propagated to a fixed
   point (dirty-line queue).
2. **Probing.** Every unknown cell is tried both ways; a value that
   contradicts is ruled out, and cells both trials agree on are set.
   Probing runs at the root and at every search node for small/medium
   puzzles, where it collapses nearly-determined instances.
3. **Placement-branching search.** When propagation stalls, the search
   branches on the line with the fewest unknown cells: if it has few
   consistent placements, each placement is tried in turn; otherwise a
   single cell of that line is branched on. Each branch is followed by
   propagation (and probing, for small/medium puzzles).
4. **Deterministic restarts.** If the fixed-order search exhausts its
   work slice, the search restarts from the probed grid with a fixed-seed
   xorshift value ordering and doubling node limits.
5. **Work budgets, never the clock.** Search is bounded by counting line
   solves, so two executions write identical bytes. A puzzle that
   exhausts its budget is answered with its best partial grid (unknowns
   written empty) — a validly formatted answer — so the rest of the set
   is still banked. Every solved grid is verified against all row and
   column clues before it is written.

## Results (local)

| Set | Score (of 1,000,000) | Wall time |
|---|---|---|
| Practice set (kit) | 600,000 (6/10 solved) | ~13 s |
| 6 fresh sets drawn with the kit generator | 600,000 each | ~11–18 s |

The house baseline (line-guess 1.0.0) scores 200,000 on the practice
set. The four 60–70 puzzles resist propagation, probing, restarts and
local search alike on every set tested, so the solver banks the six
smaller ones and spends only a short bounded attempt on the big ones,
keeping the whole run well inside the 60 s wall.

## Layout

- `main.ts` — the whole solver (entry point, `node main.ts`).
- `LICENSE` — MIT (the kit starter's license).
- `.makefun/owner.json` — claim file naming the payout wallet.
