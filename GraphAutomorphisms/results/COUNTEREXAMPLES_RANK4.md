# Rank-4 counterexamples to the Midas Conjecture (running log)

The rank-4 scan, run on 2026-12-05 with `search/run_rank4_decide2.py --no-stop`, logs to
`results/rank4_decide2_cont.out` and `results/search_log_2.csv`. It decides each graph with
`decide2.py`:

1. `fastenum` finds the minimal entry sum `m` and the least stretch `λ_m` among maps with entry
   sum `m`.
2. The complete matrix enumeration `matenum3` at `CAP = λ_m` lists every valid map with stretch
   `≤ λ_m`.

Each reported counterexample is then re-checked by **`search/verify_generic.py`**, which is
written independently of the C tools. It checks:
* the witness maps: valid graph map, irreducible, train track two ways, homotopy equivalence by
  Nielsen reduction with a Stallings-folding fallback, and exact roots;
* exhaustively, that every valid map with entry sum `≤ m` stretches by more than the witness.
  It uses only sound cuts: the Perron root is monotone, and an irreducible matrix has no zero
  column.

The conjecture's statement was not changed. The first rank-4 counterexample has its own file,
`results/COUNTEREXAMPLE_3.md`.

Edges use letter encoding `2e` = `e` forward, `2e+1` = `e` backward. `φ` lists the images of
`v0, v1, …`.

## Summary

| graph | edges | min entry sum `m`, least stretch there | witness: entry sum, stretch | min stretch (matenum3) | independent check |
|---|---|---|---|---|---|
| `r4v3_00_00_01_11_12_22` | 0-0 0-0 0-1 1-1 1-2 2-2 | 10, tribonacci ≈ 1.83929 | 13, `2cos(π/7)` ≈ 1.80194 | `2cos(π/7)` (sums 13, 15) | **VERIFIED** (`COUNTEREXAMPLE_3.md`) |
| `r4v3_00_00_01_12_12_22` | 0-0 0-0 0-1 1-2 1-2 2-2 | 10, ≈ 1.58439 (`x⁶−x⁵−x⁴+x³−x²−1`) | 11, ≈ 1.57015 (`x⁵−x⁴−x²−1`) | ≈ 1.57015 (sums 11, 12) | **VERIFIED** |
| `r4v3_00_00_01_12_12_12` | 0-0 0-0 0-1 1-2 1-2 1-2 | 12, `2cos(π/7)` ≈ 1.80194 | 13, golden ≈ 1.61803 | golden (sum 13) | **VERIFIED** |
| `r4v4_00_00_01_12_12_23_33` | 0-0 0-0 0-1 1-2 1-2 2-3 3-3 | 14, ≈ 1.72950 (`x⁶−x⁵−x⁴+x³−3x²+2x−2`) | 15, golden ≈ 1.61803 | golden (sum 15) | pending |

All four graphs have two loops at `v0` attached by a bridge.

## `r4v3_00_00_01_12_12_22`: verified

The graph has two loops at `v0` (`e0`, `e1`), the bridge `e2 : v0 → v1`, a bigon `e3, e4 : v1 → v2`,
and a loop `e5` at `v2`.

* **Witness `f`** (entry sum 11). `φ = (2, 1, 0)`, edge map
  `((7, 5, 2, 4, 8), (10,), (7,), (5, 2), (5,), (0,))`, that is,

      e0 ↦ ē3 ē2 e1 e2 e4,  e1 ↦ e5,  e2 ↦ ē3,  e3 ↦ ē2 e1,  e4 ↦ ē2,  e5 ↦ e0

  Its characteristic polynomial is `(x + 1)(x⁵ − x⁴ − x² − 1)`, so the stretch is `≈ 1.5701473`.
  The images of the free basis on `π₁` are `x2 x3, x4, x2⁻¹, x2 x1 x2⁻¹`.
* **Minimal entry sum 10.** There are 64 valid maps there, and the least stretch is
  `≈ 1.5843868`, the root of `x⁶ − x⁵ − x⁴ + x³ − x² − 1`. An example: `φ = (2, 1, 0)`,
  `((10,), (7, 8), (7,), (5, 0), (8, 7, 5), (2,))`.
* **Independent exhaustive check** of entry sums `≤ 10`: 27 364 968 assignments survive the
  cuts. 3 776 of them are irreducible with stretch `≤ λ_f`, and **0** of those are train tracks.
  `VERIFIED` (`results/verify_r4v3_00_00_01_12_12_22.out`).
* matenum3 finds stretch below `λ_m` only at `≈ 1.5701473`: 128 maps at entry sum 11 and 64 at
  entry sum 12.

## `r4v3_00_00_01_12_12_12`: verified

The graph has two loops at `v0` (`e0`, `e1`), the bridge `e2 : v0 → v1`, and a triple edge
`e3, e4, e5 : v1 → v2`.

* **Witness `f`** (entry sum 13). `φ = (1, 2, 1)`, edge map
  `((5, 2, 4), (5, 0, 4), (6,), (9,), (11,), (7, 5, 0, 4))`, that is,

      e0 ↦ ē2 e1 e2,  e1 ↦ ē2 e0 e2,  e2 ↦ e3,  e3 ↦ ē4,  e4 ↦ ē5,  e5 ↦ ē3 ē2 e0 e2

  Its characteristic polynomial is `x (x + 1)(x² + 1)(x² − x − 1)`, so the stretch is the
  **golden ratio**. The images of the free basis on `π₁` are `x2, x1, x4⁻¹ x3, x1 x3`.
* **Minimal entry sum 12.** There are 960 valid maps there, and the least stretch is
  `2cos(π/7) ≈ 1.8019377`. An example: `φ = (2, 1, 0)`,
  `((7, 8), (7, 10), (9,), (8, 11, 5, 0), (5, 2), (5,))`.
* **Independent exhaustive check** of entry sums `≤ 12`: 28 839 468 assignments survive the
  cuts (332 406 516 partial assignments were cut). 960 of them are irreducible with stretch
  `≤ λ_f`, and **0** of those are train tracks. `VERIFIED`
  (`results/verify_r4v3_00_00_01_12_12_12.out`).
* matenum3 finds stretch below `λ_m` only at the golden ratio: 96 maps, all at entry sum 13.
