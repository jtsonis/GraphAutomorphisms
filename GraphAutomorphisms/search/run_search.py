#!/usr/bin/env python3
"""Driver: decide the Midas Conjecture for every small graph, logging to results/search_log.csv.

Graphs: connected multigraphs (loops and multi-edges allowed) with every vertex of valence >= 3,
of rank r (= #E - #V + 1), up to isomorphism. Such graphs have #V <= 2r - 2.

For each graph:
1. find the minimal entry sum m of an irreducible expanding train track map, and the minimal
   stretch lambda_m among maps of entry sum m (exactly);
2. compute the Ham-Song bound S* (largest s with s < lambda_m^n + n - 1);
3. enumerate all maps with entry sum in (m, S*] and compare stretch factors exactly.
The conjecture holds for the graph iff no map in step 3 has stretch < lambda_m.

Usage: python3 run_search.py RANK [RANK ...] [--max-seconds T] [--only NAME]
"""
from __future__ import annotations

import argparse
import csv
import itertools
import math
import os
import sys
import time

import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from midas_search import (G, enumerate_fast, exact_perron, minpoly_str, trans_matrix)  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(HERE, "..", "results")
LOG = os.path.join(RESULTS, "search_log.csv")
FIELDS = ["graph", "rank", "V", "E", "edges", "min_entry_sum", "maps_at_min",
          "min_stretch_at_min", "minpoly_at_min", "hamsong_bound", "searched_up_to",
          "irr_tt_maps_by_sum", "global_min_stretch_found", "complete", "verdict", "seconds"]


# ---------------------------------------------------------------------------------------------
# Graph enumeration
# ---------------------------------------------------------------------------------------------

def canon(nv, edges):
    best = None
    for perm in itertools.permutations(range(nv)):
        es = tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in edges))
        if best is None or es < best:
            best = es
    return best


def graphs_of_rank(r):
    out = {}
    pairs_by_nv = {}
    for nv in range(1, 2 * r - 1 if r >= 2 else 2):
        ne = nv + r - 1
        pairs = [(a, b) for a in range(nv) for b in range(a, nv)]
        for combo in itertools.combinations_with_replacement(pairs, ne):
            deg = [0] * nv
            for a, b in combo:
                deg[a] += 1
                deg[b] += 1
            if min(deg) < 3:
                continue
            # connected?
            seen = {0}
            stack = [0]
            while stack:
                v = stack.pop()
                for a, b in combo:
                    for x, y in ((a, b), (b, a)):
                        if x == v and y not in seen:
                            seen.add(y)
                            stack.append(y)
            if len(seen) != nv:
                continue
            c = canon(nv, combo)
            out.setdefault(c, (nv, c))
    res = []
    for i, (c, (nv, es)) in enumerate(sorted(out.items(), key=lambda kv: (kv[1][0], kv[0]))):
        res.append(G(name_graph(r, nv, es), nv, [a for a, _ in es], [b for _, b in es]))
    return res


KNOWN = {}


def name_graph(r, nv, es):
    loops = sum(1 for a, b in es if a == b)
    if nv == 1:
        return f"rose{r}"
    if nv == 2 and loops == 0:
        return f"onion{len(es)}"
    if nv == 4 and len(es) == 6 and loops == 0 and len(set(es)) == 6:
        return "K4"
    if nv == 6 and len(es) == 9 and loops == 0 and len(set(es)) == 9:
        # simple cubic graphs on 6 vertices: K_{3,3} or the prism
        adj = {v: set() for v in range(nv)}
        for a, b in es:
            adj[a].add(b)
            adj[b].add(a)
        tri = any(b in adj[a] and c in adj[a] and c in adj[b]
                  for a in range(nv) for b in range(nv) for c in range(nv) if len({a, b, c}) == 3)
        return "prism" if tri else "K33"
    return f"r{r}v{nv}_" + "_".join(f"{a}{b}" for a, b in es)


# ---------------------------------------------------------------------------------------------
# Deciding the conjecture for one graph
# ---------------------------------------------------------------------------------------------

def decide(g: G, max_extra=10, max_seconds=None, verbose=True, jobs=1):
    t0 = time.time()
    n = g.ne
    row = dict(graph=g.name, rank=g.rank, V=g.nv, E=n, edges=g.edges_str())
    # step 1: minimal entry sum
    m, at_min = None, []
    for s in range(n + 1, n + 1 + max_extra):
        at_min = enumerate_fast(g, s, 1e9, jobs=jobs)
        if at_min:
            m = s
            break
    if m is None:
        row.update(verdict=f"no map with entry sum <= {n + max_extra}", complete=False,
                   seconds=round(time.time() - t0, 1))
        return row, None
    exact = {}

    def ex(f):
        key = f.emap
        if key not in exact:
            exact[key] = exact_perron(trans_matrix(n, f.emap))
        return exact[key]

    # exact minimum over maps with entry sum m (float screen, then exact on near-ties)
    fmin = min(f.lam for f in at_min)
    near = [f for f in at_min if f.lam < fmin + 1e-6]
    lam_m = min(ex(f) for f in near)
    best_min = [f for f in near if sp.simplify(ex(f) - lam_m) == 0]
    lam_m_f = float(lam_m)
    bound_val = lam_m ** n + n - 1           # s < bound_val
    S_star = int(math.ceil(float(sp.N(bound_val, 50)))) - 1
    if sp.N(bound_val - (S_star + 1), 60) > 0:  # guard against float rounding
        S_star += 1
    while sp.N(bound_val - S_star, 60) <= 0:
        S_star -= 1
    row.update(min_entry_sum=m, maps_at_min=len(at_min), min_stretch_at_min=f"{lam_m_f:.12f}",
               minpoly_at_min=minpoly_str(lam_m), hamsong_bound=S_star)
    if verbose:
        print(f"[{g.name}] m={m} ({len(at_min)} maps), lambda_m={lam_m_f:.9f} "
              f"[{minpoly_str(lam_m)}], Ham-Song bound S*={S_star}", flush=True)
    # step 3: everything with entry sum in (m, S*]
    counter = None
    global_min = lam_m_f
    searched = m
    counts_all = {m: enumerate_fast.last_count}
    for s in range(m + 1, S_star + 1):
        if max_seconds is not None and time.time() - t0 > max_seconds:
            break
        found = enumerate_fast(g, s, lam_m_f, jobs=jobs)
        counts_all[s] = enumerate_fast.last_count
        for f in found:
            e = ex(f)
            if sp.N(e - lam_m, 60) < 0:
                counter = f
                break
            global_min = min(global_min, float(e))
        searched = s
        if verbose:
            print(f"   s={s}: {enumerate_fast.last_count} irreducible train tracks, "
                  f"{len(found)} within float tolerance of lambda_m  ({time.time() - t0:.0f}s)",
                  flush=True)
        if counter:
            global_min = float(ex(counter))
            break
    complete = counter is not None or searched >= S_star
    if counter is not None:
        verdict = "COUNTEREXAMPLE"
    elif complete:
        verdict = "holds (exhaustive up to Ham-Song bound)"
    else:
        verdict = f"no counterexample up to entry sum {searched} (incomplete)"
    row.update(searched_up_to=searched,
               irr_tt_maps_by_sum=";".join(f"{k}:{v}" for k, v in sorted(counts_all.items())),
               global_min_stretch_found=f"{global_min:.12f}", complete=complete,
               verdict=verdict, seconds=round(time.time() - t0, 1))
    return row, (counter, best_min, lam_m)


def append_log(row):
    os.makedirs(RESULTS, exist_ok=True)
    new = not os.path.exists(LOG)
    with open(LOG, "a", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=FIELDS)
        if new:
            w.writeheader()
        w.writerow({k: row.get(k, "") for k in FIELDS})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ranks", type=int, nargs="+")
    ap.add_argument("--max-seconds", type=float, default=None)
    ap.add_argument("--only", default=None)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--skip-complete", action="store_true",
                    help="skip graphs already logged as complete in results/search_log.csv")
    a = ap.parse_args()
    done = set()
    if a.skip_complete and os.path.exists(LOG):
        with open(LOG) as fh:
            done = {r["graph"] for r in csv.DictReader(fh) if r["complete"] == "True"}
    for r in a.ranks:
        gs = graphs_of_rank(r)
        print(f"rank {r}: {len(gs)} graphs", flush=True)
        for g in gs:
            if a.list:
                print("  ", g.name, g.nv, g.ne, g.edges_str())
                continue
            if a.only and g.name != a.only:
                continue
            if g.name in done:
                continue
            row, info = decide(g, max_seconds=a.max_seconds, jobs=a.jobs)
            append_log(row)
            print(f"=> {g.name}: {row['verdict']}", flush=True)
            if info and info[0] is not None:
                c = info[0]
                print("COUNTEREXAMPLE FOUND", g.name, c.phi, c.emap, flush=True)
                with open(os.path.join(RESULTS, "COUNTEREXAMPLE_RAW.txt"), "a") as fh:
                    fh.write(f"{g.name} V={g.nv} edges={g.edges_str()} phi={c.phi} "
                             f"emap={c.emap} best_min={info[1][0].emap} lam_m={info[2]}\n")
                return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
