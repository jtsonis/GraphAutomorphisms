#!/usr/bin/env python3
"""Find a homotopy inverse (g, h, k) of a graph map f, as needed by
`GraphMap.isHomotopyEquiv_of_homotopy` (HomotopyInverse.lean):
  g a graph map, h_v : v -> g(f(v)) and k_w : w -> f(g(w)) paths, with
  reduce(g(f(e))) = reduce(h_src^-1 e h_tgt)  and  reduce(f(g(e))) = reduce(k_src^-1 e k_tgt).
Search: vertex map psi, short paths h_v, then g(e) by brute force over short paths edge by edge
(each edge equation for e only involves g on the letters of f(e), so we order edges and prune)."""
import itertools, sys
sys.path.insert(0, '.')
import verify_counterexample as V

def paths_upto(u, w, L):
    out = [()] if u == w else []
    def dfs(p, v):
        if len(p) == L:
            return
        for d in range(2 * V.NE):
            if V.start(d) == v and (not p or d != p[-1] ^ 1):
                q = p + (d,)
                if V.finish(d) == w:
                    out.append(q)
                dfs(q, V.finish(d))
    dfs((), u)
    return out

def find(phi, F, LH=2, LG=4, LK=3):
    n = V.NE
    for psi in itertools.product(range(V.NV), repeat=V.NV):
        # edges sorted so that equations become checkable as soon as possible
        Hc = [paths_upto(v, psi[phi[v]], LH) for v in range(V.NV)]
        if any(not c for c in Hc):
            continue
        Gc = [[p for p in paths_upto(psi[V.SRC[e]], psi[V.TGT[e]], LG) if p] for e in range(n)]
        for H in itertools.product(*Hc):
            target = [V.reduce(V.inv(H[V.SRC[e]]) + (2 * e,) + H[V.TGT[e]]) for e in range(n)]
            # order edges: equation e needs g on edges in F[e]
            need = [set(d >> 1 for d in F[e]) for e in range(n)]
            order = []
            assigned = set()
            eqs_done = set()
            # greedy: assign g-edges, check equations whose needs are satisfied
            gedges = sorted(range(n), key=lambda x: -sum(x in s for s in need))
            def rec(i, G):
                if i == n:
                    return dict(G)
                e = gedges[i]
                for p in Gc[e]:
                    G[e] = p
                    ok = True
                    for q in range(n):
                        if need[q] <= set(G) and e in need[q]:
                            img = V.reduce(tuple(x for d in F[q] for x in (G[d >> 1] if d % 2 == 0 else V.inv(G[d >> 1]))))
                            if img != target[q]:
                                ok = False
                                break
                    if ok:
                        r = rec(i + 1, G)
                        if r:
                            return r
                    del G[e]
                return None
            G = rec(0, {})
            if not G:
                continue
            Gt = tuple(G[e] for e in range(n))
            # k: w -> phi(psi(w)) with reduce(f(g(e))) = reduce(k_src^-1 e k_tgt)
            fg = [V.reduce(V.apply(F, Gt[e])) for e in range(n)]
            Kc = [paths_upto(w, phi[psi[w]], LK) for w in range(V.NV)]
            for K in itertools.product(*Kc):
                if all(fg[e] == V.reduce(V.inv(K[V.SRC[e]]) + (2 * e,) + K[V.TGT[e]]) for e in range(n)):
                    return dict(psi=psi, g=Gt, h=H, k=K)
    return None

if __name__ == "__main__":
    for name, phi, F in (("f", V.PHI, V.F), ("f_min", (2, 1, 1, 0), V.F_MIN)):
        print(name, find(phi, F), flush=True)
