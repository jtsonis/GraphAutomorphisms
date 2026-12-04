# Midas Conjecture — progress log

Conjecture (`MidasConjecture.lean`): among irreducible expanding train track maps of a graph `G`,
some map has both the smallest transition-matrix entry sum and the smallest stretch factor.

Previously proved in Lean: the `n`-rose, the `n`-onion (`n ≥ 3`), the tetrahedron `K₄`.

---

## 2026-12-04 — Milestone 1: complete computational search, ranks 2–3 (rank 4 running)

### What was built

* `search/midas_search.py` — generalizes `search/k4search.py` (the original K₄ script) to any finite
  graph in the sense of `TrainTrack.Graph` (loops and multi-edges allowed). Same validity checks as
  the Lean definitions:
  * homotopy equivalence — induced map on π₁ is onto (Stallings folding; free groups are Hopfian),
    which is equivalent to the groupoid-bijection definition `GraphMap.IsHomotopyEquiv` on a
    connected graph;
  * train track — closure of the turns taken by edge images under `Df` has no degenerate turn
    (equivalent to `GraphMap.IsTrainTrack`: no iterate of an edge backtracks);
  * irreducible, expanding.
* `search/fastenum.c` — the same enumeration in C (~100× faster). It outputs candidates only; every
  candidate is re-checked in Python (irreducibility, train track, homotopy equivalence) and every
  stretch comparison that matters is done in exact arithmetic (sympy real roots of the
  characteristic polynomial).
* `search/crosscheck.py` — the pure-Python and C enumerators produce **identical** sets of valid maps
  on every rank-2 and rank-3 graph for entry sums `n+1 … n+4` (72/72 comparisons,
  `results/crosscheck.out`).
* `search/run_search.py` — the driver; logs every graph to `results/search_log.csv`.

### Key idea: the search is a *decision procedure*, not a sample

Let `m` be the minimal entry sum and `λ_m` the smallest stretch among maps of entry sum `m`. The
Ham–Song lemma (`Ham_Song`, already in Lean) gives `ρⁿ ≥ s − n + 1` for any irreducible `n×n` matrix
with entry sum `s`. So a map beating `λ_m` has `s < λ_mⁿ + n − 1`, and searching every map with
entry sum up to that bound **decides** the conjecture for the graph.

### Graphs searched

Connected multigraphs, every vertex of valence ≥ 3 (core graphs), up to isomorphism:
3 of rank 2, 15 of rank 3, 111 of rank 4.

### Results so far

See `results/search_log.csv` (one row per graph) and `results/run_r234.out` (full output).
All rank-2 and rank-3 graphs: **the conjecture holds** (exhaustive up to the Ham–Song bound), except the
rank-2 barbell (two loops joined by a bridge), which has no irreducible train track map with entry
sum ≤ 13 at all (so the conjecture is vacuous there if none exist; not proved).

Notable: the rank-3 graph `r3v3_01_01_02_02_12` (doubled edges 0–1 and 0–2, single edge 1–2) has
minimal stretch `≈ 1.16730`, the root of `x⁵ − x − 1`, smaller than the plastic number (the
minimum for the 3-rose and K₄). Its minimal entry sum is `n + 1 = 6`.

### What failed / bugs found

* The first Python enumerator built edge-coverage bitmasks with `sum` instead of bitwise OR, so a
  path crossing an edge in both directions corrupted the mask and some valid maps were pruned (it
  reported min entry sum 7 instead of 6 on one graph). Caught because the C version disagreed;
  fixed, and the cross-check above now passes. The original `k4search.py` did not have this
  pruning and is unaffected.
* The Mathlib build cache host was blocked by the cloud environment's network; a dedicated
  environment allowing `cache.mathlib.org` and `releases.lean-lang.org` fixed it.

### Next ideas

* Lean: a *family* theorem for loopless graphs — entry sum `n+1` forces stretch ≥ μₙ (root of
  `xⁿ − x − 1`) because a reduced length-2 path cannot cross the same non-loop edge twice; entry sum
  ≥ `n+2` forces it by Ham–Song. Hence Midas holds for every loopless graph with a sum-`(n+1)` map
  of stretch μₙ (e.g. `r3v3_01_01_02_02_12`).
