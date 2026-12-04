#!/usr/bin/env python3
"""Simulate, in Python, the kernel-checked finite-range certificate of `Tetrahedron.lean`
generalized to another graph, *before* generating Lean code.

For a graph with n edges, minimal entry sum m, minimal stretch lambda_m (an algebraic integer with
minimal polynomial x^d = sum_k c_k x^k, c_k >= 0) and Ham-Song bound S*, every edge assignment E
with entry sum <= S* (each edge image a nonempty reduced path between the images of its endpoints)
must pass

    check E := notIrr E || notTT E || (m <= lenSum E && (certR E || certP E))

where (exactly as in Tetrahedron.lean)
  * notIrr: a proper closed edge set (forward closure of e0, or complement of backward closure);
  * notTT : some iterate f^k(e), 1 <= k <= K_TT, backtracks;
  * certR : v = (1 + M)^K_R 1 satisfies  P v <= Q (M v)  with P/Q > lambda_m;
  * certP : some v with entries in {1, lam, ..., lam^(d-1)} satisfies lam v <= M v coefficientwise
            in N[lam] (reducing lam^d by the minimal polynomial).
Assignments that do not cover every edge are skipped (they are reducible).
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

from midas_search import G, reduced_paths, inv_path


def lenmask(p):
    m = 0
    for d in p:
        m |= 1 << (d >> 1)
    return m


def mat(n, E):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for d in E[i]:
            M[i][d >> 1] += 1
    return M


def not_irr(n, E):
    masks = [lenmask(p) for p in E]
    full = (1 << n) - 1

    def proper_closed(C):
        if C == 0 or C == full:
            return False
        return all(not (C >> k) & 1 or (masks[k] | C) == C for k in range(n))

    C = 1
    for _ in range(n - 1):
        for k in range(n):
            if (C >> k) & 1:
                C |= masks[k]
    if proper_closed(C):
        return True
    B = 1
    for _ in range(n - 1):
        for k in range(n):
            if masks[k] & B:
                B |= 1 << k
    return proper_closed(full ^ B)


def img(E, d):
    return E[d >> 1] if d % 2 == 0 else inv_path(E[d >> 1])


def not_tt(n, E, K):
    for k in range(1, K + 1):
        for e in range(n):
            w = [2 * e]
            for _ in range(k):
                w = [x for d in w for x in img(E, d)]
            if any(a == b ^ 1 for a, b in zip(w, w[1:])):
                return True
    return False


def cert_r(n, E, P, Q, K):
    M = mat(n, E)
    v = [1] * n
    for _ in range(K):
        v = [v[i] + sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
    if v[0] <= 0:
        return False
    Mv = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
    return all(P * v[i] <= Q * Mv[i] for i in range(n))


def lam_times(c, a):
    """coefficients of lam * (sum a_k lam^k), with lam^d = sum c_k lam^k."""
    d = len(c)
    out = [0] * d
    for k in range(d - 1):
        out[k + 1] += a[k]
    for k in range(d):
        out[k] += a[d - 1] * c[k]
    return out


def cert_p(n, E, c, ents=None, used=None):
    """ents: the allowed coefficient vectors (default: all nonzero 0/1 vectors), tried in the
    same order as `FiniteRange.anyVec`; `used` collects the entries of successful vectors."""
    d = len(c)
    M = mat(n, E)
    monos = ents if ents is not None else [t for t in itertools.product((0, 1), repeat=d) if any(t)]
    for V in itertools.product(monos, repeat=n):
        if sum(V[0]) == 0:
            continue
        ok = True
        for i in range(n):
            lhs = lam_times(c, V[i])
            rhs = [sum(M[i][j] * V[j][k] for j in range(n)) for k in range(d)]
            if any(l > r for l, r in zip(lhs, rhs)):
                ok = False
                break
        if ok:
            if used is not None:
                for t in V:
                    used[tuple(t)] = used.get(tuple(t), 0) + 1
            return True
    return False


def simulate(g: G, m: int, S: int, c, P, Q, K_R=6, K_TT=4, verbose=True, ents=None, used=None):
    n = g.ne
    paths = reduced_paths(g, S - (n - 1))
    usedv = used
    stats = dict(leaves=0, uncovered=0, notIrr=0, notTT=0, certR=0, certP=0, fail=0)
    fails = []
    full = (1 << n) - 1
    for phi in itertools.product(range(g.nv), repeat=g.nv):
        cand = [paths[(phi[g.src[e]], phi[g.tgt[e]])] for e in range(n)]

        def rec(k, used, E):
            if k == n:
                stats["leaves"] += 1
                if any(True for _ in [0]) and (lenmask_all(E) != full):
                    stats["uncovered"] += 1
                    return
                if not_irr(n, E):
                    stats["notIrr"] += 1
                elif not_tt(n, E, K_TT):
                    stats["notTT"] += 1
                elif m <= used and cert_r(n, E, P, Q, K_R):
                    stats["certR"] += 1
                elif m <= used and cert_p(n, E, c, ents, usedv):
                    stats["certP"] += 1
                else:
                    stats["fail"] += 1
                    fails.append((phi, tuple(E)))
                return
            maxlen = (S - (n - 1 - k)) - used
            for p in cand[k]:
                if len(p) > maxlen:
                    break
                rec(k + 1, used + len(p), E + [p])

        rec(0, 0, [])
    if verbose:
        print(stats)
    return stats, fails


def lenmask_all(E):
    m = 0
    for p in E:
        m |= lenmask(p)
    return m


if __name__ == "__main__":
    from run_search import graphs_of_rank
    name = sys.argv[1]
    m, S = int(sys.argv[2]), int(sys.argv[3])
    c = [int(x) for x in sys.argv[4].split(",")]
    P, Q = int(sys.argv[5]), int(sys.argv[6])
    g = next(x for x in graphs_of_rank(int(name[1])) if x.name == name)
    st, fails = simulate(g, m, S, c, P, Q)
    for f in fails[:10]:
        print("FAIL", f)
