# Search for a second Midas counterexample: notes

Branch `second-counterexample` (worktree, independent of the main checkout).

## Outcome

**Second counterexample found: `r3v4_01_01_02_13_23_23`** (edges `0-1 0-1 0-2 1-3 2-3 2-3`, two
bigons joined by two edges; cubic, no loops, no separating edge). The minimal entry sum is 9, and
every valid map with entry sum 9 has stretch exactly the golden ratio. The global minimum stretch
is the supergolden ratio `≈ 1.46557` (`x³ − x² − 1`), attained only at entry sum 10. Write-up:
`results/COUNTEREXAMPLE_2.md`. Independent verification: `results/verify_counterexample_2.out`
(`VERIFIED`). As instructed, the graph search stopped there.

## Tools written (in `search/`)

* `matenum2.c`: the scratch `matenum.c`, generalized. The graph comes from argv, NE ≤ 12,
  NV ≤ 8. Improvements over the original:
  * `rho(M) ≥ CAP + 1e-6` is tested exactly by the M-matrix criterion (Gaussian elimination
    on `cI − M` without pivoting; all pivots positive ⇔ `ρ(M) < c`). This replaces the weaker
    Collatz–Wielandt lower bound.
  * Row-parity pruning (odd-degree vertices of a row's edge counts must be
    `{φ(src)} Δ {φ(tgt)}`).
  * Irreducibility closure pruning: every assigned row must reach an unassigned row. This was
    the big win, 16× on the worst vertex maps.
  * Realization and the train-track test are done in C.

  Validation on `r3v4_00_01_12_13_23_23` at cap 1.6180339888: exactly **32 valid maps,
  8 matrices, all of stretch (1+√5)/2**, as required. Time: 5 min → 3.4 min on 4 cores; the
  original took ≈ 50 min.
* `matenum3.c`: the same, but the matrix enumeration is done once for all vertex maps. The
  vertex map becomes a CSP attached to the partial matrix (support constraints from
  `pairmask[S]`, parity constraints once a row's counts are final), kept arc-consistent at every
  node. Validation: the same 32 maps / 8 matrices in 14 s on 4 cores (41 s single core). Parallel
  split: subtrees at rows-depth 2, round robin.
* `matsearch2.py`: driver and parser. It re-checks every C map (graph map, train track,
  irreducible) in Python, adds the homotopy-equivalence test (Stallings), and groups the maps by
  matrix with exact sympy Perron roots.
* `decide2.py`: decides one graph.
  1. `fastenum` gives `m` and `λ_m`.
  2. `matenum3` runs with `CAP = λ_m`.
  3. A consistency check confirms that all maps attaining `λ_m` at `m` reappear.
  4. An exact comparison follows.

  It logs to `results/search_log_2.csv` (with the extra `method` column).
* `crosscheck_mat.py`: for each entry sum `s ≤ SMAX`, compares the set of valid maps with
  stretch ≤ CAP from `matenum3` against `fastenum`. All agree:
  * first counterexample graph, cap = tribonacci, `s ≤ 15`;
  * new graph, cap = golden, `s ≤ 15`.
* `verify_counterexample_2.py`: `verify_counterexample.py` with the data block replaced.

## Soundness of the matrix method (why "no map below λ_m" is complete)

Every valid map's transition matrix `M` passes every pruning test:
* row `i`'s support is the edge set of a path between the images of `eᵢ`'s endpoints, so it is
  connected and contains both, and the degree parity is right;
* `M` is irreducible;
* `ρ(M) ≤ CAP`.

Partial matrices (unassigned rows zero, entries not yet incremented) are entrywise ≤ `M`, so they
have `ρ ≤ ρ(M)`. Partial supports already closed off from the unassigned rows would make `M`
reducible. The float test prunes only when `ρ ≥ CAP + 1e-6 − tiny`, so the float margin only
ever keeps extra matrices. Every printed map is then re-checked exactly.

## Graphs decided (see `results/search_log_2.csv`)

| graph | m | λ_m | verdict | method |
|---|---|---|---|---|
| r3v4_01_01_02_13_23_23 | 9 | golden | **COUNTEREXAMPLE** (stretch 1.46557 at sum 10) | fastenum + matenum3 |

The first counterexample graph was used only for validation. It is not logged as newly decided.

## Not done (stopped after the counterexample, as instructed)

* Rank-2 barbell: see the addendum below if present.
* Rank-4 graphs: not started.
