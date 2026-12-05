#!/usr/bin/env python3
"""Decide the Midas Conjecture for one graph with the matrix method (no Ham-Song bound needed).

1. m = minimal entry sum of a valid map (irreducible expanding train-track homotopy
   equivalence), lambda_m = minimal stretch among maps with entry sum m (fastenum, exact).
2. matenum3 with CAP = lambda_m: every valid map with stretch <= lambda_m (+1e-6 float margin)
   is produced; compare exactly.  A valid map with stretch < lambda_m is a counterexample;
   otherwise the conjecture holds for the graph (modulo the 1e-6 floating-point pruning margin,
   which only ever keeps extra matrices).
   Consistency check: the maps of step 1 achieving lambda_m must reappear in step 2.

Usage: python3 decide2.py "NV; a-b a-b ..." [--name NAME] [--jobs J] [--max-extra K]
Appends a row to results/search_log_2.csv.
"""
from __future__ import annotations

import argparse
import csv
import os
import sys
import time

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from midas_search import enumerate_fast, exact_perron, minpoly_str, trans_matrix  # noqa: E402
from matsearch2 import parse_graph, run_c, parse  # noqa: E402

RESULTS = os.path.join(HERE, "..", "results")
LOG = os.path.join(RESULTS, "search_log_2.csv")
FIELDS = ["graph", "rank", "V", "E", "edges", "min_entry_sum", "maps_at_min",
          "min_stretch_at_min", "minpoly_at_min", "hamsong_bound", "searched_up_to",
          "irr_tt_maps_by_sum", "global_min_stretch_found", "complete", "verdict", "seconds",
          "method"]
WORK = os.environ.get("MATWORK", "/tmp/claude-0/s/436186770276/scratchpad/work")


def append_log(row):
    new = not os.path.exists(LOG)
    with open(LOG, "a", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=FIELDS)
        if new:
            w.writeheader()
        w.writerow({k: row.get(k, "") for k in FIELDS})


def decide(g, jobs=4, max_extra=12, verbose=True):
    t0 = time.time()
    n = g.ne
    row = dict(graph=g.name, rank=g.rank, V=g.nv, E=n, edges=g.edges_str())
    m, at_min, counts = None, [], {}
    for s in range(n + 1, n + 1 + max_extra):
        at_min = enumerate_fast(g, s, 1e9, jobs=jobs)
        counts[s] = enumerate_fast.last_count
        if verbose:
            print(f"[{g.name}] s={s}: {len(at_min)} valid maps ({time.time()-t0:.0f}s)", flush=True)
        if at_min:
            m = s
            break
    if m is None:
        row.update(verdict=f"no map with entry sum <= {n + max_extra}", complete=False,
                   seconds=round(time.time() - t0, 1), method="fastenum")
        return row, None
    exact = {}

    def ex(emap):
        if emap not in exact:
            exact[emap] = exact_perron(trans_matrix(n, emap))
        return exact[emap]

    fmin = min(f.lam for f in at_min)
    near = [f for f in at_min if f.lam < fmin + 1e-6]
    lam_m = min(ex(f.emap) for f in near)
    best = [f for f in near if sp.N(ex(f.emap) - lam_m, 60) == 0]
    lam_f = float(lam_m)
    row.update(min_entry_sum=m, maps_at_min=len(at_min), min_stretch_at_min=f"{lam_f:.12f}",
               minpoly_at_min=minpoly_str(lam_m),
               irr_tt_maps_by_sum=";".join(f"{k}:{v}" for k, v in sorted(counts.items())))
    if verbose:
        print(f"[{g.name}] m={m}, lambda_m={lam_f:.10f} [{minpoly_str(lam_m)}], "
              f"{len(best)} maps attain it ({time.time()-t0:.0f}s)", flush=True)
    os.makedirs(WORK, exist_ok=True)
    files, tot = run_c(g, lam_f, jobs, os.path.join(WORK, g.name))
    nlines, found, res = parse(g, files)
    if verbose:
        print(f"[{g.name}] matenum3 cap={lam_f:.10f}: support matrices={tot[0]} leaves={tot[1]} "
              f"realizable={tot[2]} tt maps={tot[3]} valid={len(found)} matrices={len(res)} "
              f"({time.time()-t0:.0f}s)", flush=True)
    found_set = {(phi, e) for phi, e in found}
    missing = [f for f in best if (f.phi, f.emap) not in found_set]
    if missing:
        raise AssertionError(f"consistency failure: {len(missing)} lambda_m maps not found")
    counter = None
    gmin = lam_m
    below = []
    for r, M, cp, fs in res:
        if sp.N(r - lam_m, 60) < 0:
            below.append((r, M, fs))
            if counter is None or float(r) < float(gmin):
                counter, gmin = (r, M, fs), r
    sums_found = sorted({sum(map(sum, M)) for r, M, cp, fs in res})
    if counter is not None:
        verdict = "COUNTEREXAMPLE"
    else:
        verdict = "holds (matrix enumeration below lambda_m)"
    row.update(global_min_stretch_found=f"{float(gmin):.12f}", complete=True, verdict=verdict,
               seconds=round(time.time() - t0, 1),
               searched_up_to=f"all stretch <= lambda_m (sums found {sums_found})",
               method=f"fastenum(m)+matenum3(cap=lambda_m)")
    return row, (counter, below, best, lam_m, res)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("graph")
    ap.add_argument("--name", default=None)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--max-extra", type=int, default=12)
    ap.add_argument("--nolog", action="store_true")
    a = ap.parse_args()
    g = parse_graph(a.graph, a.name or a.graph)
    row, info = decide(g, jobs=a.jobs, max_extra=a.max_extra)
    if not a.nolog:
        append_log(row)
    print(f"=> {g.name}: {row['verdict']}  ({row['seconds']}s)", flush=True)
    if info and info[0] is not None:
        r, M, fs = info[0]
        print(f"COUNTEREXAMPLE {g.name}: stretch {float(r):.12f} [{sp.minimal_polynomial(r, sp.Symbol('x'))}] "
              f"< lambda_m {float(info[3]):.12f}; sum {sum(map(sum, M))}")
        for phi, e in fs:
            print("   ", phi, e)
        if a.nolog:
            return 2
        with open(os.path.join(RESULTS, "COUNTEREXAMPLE_2_RAW.txt"), "a") as fh:
            for rr, MM, ffs in info[1]:
                for phi, e in ffs:
                    fh.write(f"{g.name} V={g.nv} edges={g.edges_str()} phi={phi} emap={e} "
                             f"stretch={float(rr):.12f} lam_m={float(info[3]):.12f} "
                             f"best_min={info[2][0].phi} {info[2][0].emap}\n")
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
