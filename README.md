# Tiny Nonogram Solver

Deterministic nonogram solver in a single TypeScript file (`main.ts`, Node 22,
no dependencies). Built for make.fun's "Build the best nonogram solver,
2 December 2026" bounty.

## How it works

- **Exact DP line solver** — for each row/column, enumerates every placement of
  its blocks consistent with the cells already known and intersects them to fix
  forced cells.
- **Constraint propagation** — line solving runs over rows and columns with a
  work queue until a fixed point.
- **Intersection probing** — each unknown cell is tried both ways; a
  contradiction adopts the surviving trial, otherwise the two trials'
  agreements are intersected.
- **Size-budgeted backtracking** — depth-first search branching on the line with
  the fewest remaining placements, with a per-puzzle node budget derived from
  puzzle size only (`500 + floor(cells / 10)`).

## Running it

One run answers a whole set of 10 puzzles:

```
node main.ts
```

It reads `/input/i001..i010/puzzle.txt` and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row),
creating each output directory itself.

## Determinism and budget

The solver never reads the wall clock, the network, or the environment: work
is budgeted by puzzle size and node count only, so two executions produce
byte-identical outputs. On the competition's practice set it scores
600,000/1,000,000 (the six smaller puzzles solved; the four 60–70 random
~50%-dense grids defeat line solving, probing and single-cell search) in
~12 s of the 60 s wall budget — well above the house baseline
(line-guess 1.0.0, 200,000 on the same set).

## Licence

MIT — see `LICENSE`.
