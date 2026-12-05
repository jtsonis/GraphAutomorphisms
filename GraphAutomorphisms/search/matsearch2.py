#!/usr/bin/env python3
"""Driver for matenum2.c: all irreducible expanding train-track homotopy equivalences of a graph
with stretch <= CAP (complete, independent of any entry-sum bound).

Usage:
  python3 matsearch2.py "NV; s-t s-t ..." CAP [--jobs J] [--out PREFIX]
  python3 matsearch2.py --parse "NV; edges" FILE...   (post-process existing C output)
The edge list is e.g. "4; 0-0 0-1 1-2 1-3 2-3 2-3".

Prints the valid maps grouped by transition matrix, sorted by exact Perron root.
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from midas_search import G, Pi1, is_homotopy_equiv, is_irreducible_masks, is_train_track, trans_matrix  # noqa

EXE = os.path.join(HERE, "matenum3")
X = sp.Symbol("x")


def parse_graph(spec, name="g"):
    nv, es = spec.split(";")
    pairs = [tuple(map(int, e.split("-"))) for e in es.split()]
    return G(name, int(nv), [a for a, _ in pairs], [b for _, b in pairs])


def run_c(g, cap, jobs, prefix):
    if not os.path.exists(EXE) or os.path.getmtime(EXE) < os.path.getmtime(EXE + ".c"):
        subprocess.run(["gcc", "-O2", "-o", EXE, EXE + ".c", "-lm"], check=True)
    args = [EXE, str(g.nv), str(g.ne)] + list(map(str, g.src)) + list(map(str, g.tgt)) + [repr(cap)]
    procs, files = [], []
    for k in range(jobs):
        fo = f"{prefix}_{k}.out"
        fe = f"{prefix}_{k}.err"
        files.append(fo)
        procs.append(subprocess.Popen(args + [str(k), str(jobs)], stdout=open(fo, "w"), stderr=open(fe, "w")))
    for p in procs:
        if p.wait() != 0:
            raise RuntimeError("matenum3 failed")
    stats = [open(f"{prefix}_{k}.err").read().split() for k in range(jobs)]
    tot = [sum(int(s[i]) for s in stats) for i in (1, 3, 5, 7)]
    return files, tot


def exact_rho(M):
    cp = sp.Matrix(M).charpoly(X).as_expr()
    return max(sp.real_roots(sp.Poly(cp, X))), cp


def parse(g, files):
    pi = Pi1(g)
    found = []
    nlines = 0
    for fn in files:
        for line in open(fn):
            if not line.startswith("F"):
                continue
            nlines += 1
            head, *rest = line[1:].split("|")
            phi = tuple(int(x) for x in head.split())
            emap = []
            for chunk in rest:
                xs = [int(x) for x in chunk.split()]
                assert xs[0] == len(xs) - 1
                emap.append(tuple(xs[1:]))
            emap = tuple(emap)
            # independent re-checks of the C output
            for e, p in enumerate(emap):
                assert g.start(p[0]) == phi[g.src[e]] and g.finish(p[-1]) == phi[g.tgt[e]]
                assert all(g.finish(a) == g.start(b) and b != a ^ 1 for a, b in zip(p, p[1:]))
            assert is_train_track(g.ne, emap) and is_irreducible_masks(g.ne, emap)
            if is_homotopy_equiv(pi, phi, emap):
                found.append((phi, emap))
    mats = {}
    for phi, e in found:
        M = tuple(tuple(int(v) for v in r) for r in trans_matrix(g.ne, e))
        mats.setdefault(M, []).append((phi, e))
    res = []
    for M, fs in mats.items():
        r, cp = exact_rho(M)
        res.append((r, M, cp, fs))
    res.sort(key=lambda t: (float(t[0]), sum(map(sum, t[1]))))
    return nlines, found, res


def report(res, verbose_maps=3):
    for r, M, cp, fs in res:
        print(f"rho={float(r):.10f} minpoly={sp.minimal_polynomial(r, X)} sum={sum(map(sum, M))} "
              f"maps={len(fs)} M={[list(x) for x in M]}")
        for phi, e in fs[:verbose_maps]:
            print("     ", phi, e)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("graph")
    ap.add_argument("cap", nargs="?")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--out", default=None)
    ap.add_argument("--parse", nargs="*", default=None)
    a = ap.parse_args()
    g = parse_graph(a.graph)
    if a.parse is not None:
        files = a.parse
    else:
        prefix = a.out or "/tmp/matenum2"
        files, tot = run_c(g, float(a.cap), a.jobs, prefix)
        print(f"C: support_matrices={tot[0]} leaves={tot[1]} realizable={tot[2]} train_track_maps={tot[3]}")
    nlines, found, res = parse(g, files)
    print(f"tt maps={nlines} valid (HE) maps={len(found)} matrices={len(res)}")
    report(res)


if __name__ == "__main__":
    main()
