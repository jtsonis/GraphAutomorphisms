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

* Rank-4 graphs: not started.

## Addendum: the rank-2 barbell has no valid map at all (so Midas holds vacuously there)

Barbell `r2v2_00_01_11`: loop `a` at `v0`, bridge `c : v0 → v1`, loop `b` at `v1`.

**Computation.** `matsearch2.py "2; 0-0 0-1 1-1" CAP` was run.
* With `CAP = 2.5`: 160 irreducible train track maps, none a homotopy equivalence.
* With `CAP = 4`: 31 936 irreducible train track maps, again none a homotopy equivalence.

So no valid map has stretch ≤ 4. A run with `CAP = 6` aborted: a row exceeded the path-length
limit `MAXLEN = 64` of `matenum3.c`, so that cap is not covered by the computation.

**Proof that no valid map exists (any stretch).** Suppose `f` is an irreducible expanding train
track homotopy equivalence of the barbell.

1. *Every turn taken by an iterate `f^k(e)` is legal.* Its `Df^j`-images are turns taken by
   `f^{k+j}(e)`, which is reduced by the train track property. So they are never degenerate.
2. *`f^k(c)` crosses `c` at least 3 times for some `k`.* The transition matrix `M` is irreducible
   with `ρ(M) > 1`, so `(M^k)_{cc}` is unbounded.
3. *All four turns `{c_out, a_out}`, `{c_out, a_in}`, `{c_in, b_out}`, `{c_in, b_in}` are legal.*
   - In a reduced path in the barbell, the crossings of the bridge alternate `c, c̄, c, …`.
   - Between `c̄` and the next `c` there is `a^n` with `n ≠ 0`, and between `c` and the next
     `c̄` there is `b^m` with `m ≠ 0`.
   - With at least 3 crossings, `f^k(c)` contains a segment `c̄ a^{±n} c` and a segment
     `c b^{±m} c̄`.
   - The segment `c̄ a^n c` takes the turns `{c_out, a_out}` and `{a_in, c_out}`. The segment
     `c̄ ā^n c` takes the same two turns, in the other order. The same holds at `v1`.
   - By step 1, all four turns are legal.
4. *The commutator loop is legal.* With basepoint `v0`, `π₁ = ⟨x = a, y = c b c̄⟩`. The loop
   `γ = a c b c̄ ā c b̄ c̄` represents `[x, y]` and is cyclically reduced. Cyclically, it takes
   exactly the four turns of step 3, so it is a legal loop.
5. Hence `f^k(γ)` is again a legal, cyclically reduced loop. Its edge length is the sum of the
   row sums of `M^k` over the edges of `γ`, which is unbounded.
6. But `f` is a homotopy equivalence, so it induces an automorphism of `F₂` (after a change of
   basepoint). By Nielsen's theorem, every automorphism of `F₂` maps `[x, y]` to a conjugate of
   `[x, y]^{±1}`. So the free homotopy class of `f^k(γ)` is that of `γ^{±1}`. Its unique
   cyclically reduced representative has length 8. This contradicts step 5.

So the barbell carries no irreducible expanding train track homotopy equivalence. Then
`MidasConjecture` holds for it vacuously: its hypothesis `∃ f, f.IsIrreducibleTrainTrack` is
false.

This completes rank 2. The conjecture holds for the 2-rose, the 3-onion (theta graph), and the
barbell (vacuously).

The argument uses rank 2 in an essential way, through Nielsen's commutator theorem. It does not
forbid valid maps on other graphs with a bridge: the first counterexample graph has a bridge and
carries valid maps.
