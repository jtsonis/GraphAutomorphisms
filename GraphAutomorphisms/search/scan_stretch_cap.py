"""Scan the counterexample graph r3v4_00_01_12_13_23_23 by exact entry sum with fastenum.

Usage: python3 scan_stretch_cap.py CAP SMIN SMAX PRUNE
Prints every valid map (irreducible expanding train track homotopy equivalence) with entry sum in
[SMIN, SMAX] and float stretch < CAP + 1e-9. With PRUNE=1, partial assignments whose
Collatz-Wielandt lower bound exceeds CAP are cut (then COUNT counts survivors only)."""
import sys, time, subprocess as sp
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from midas_search import G, Pi1, is_irreducible_masks, is_train_track, is_homotopy_equiv, trans_matrix, perron_float
FAST = __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "fastenum")
g = G("cex", 4, [0,0,1,1,2,2], [0,1,2,3,3,3])
pi = Pi1(g)
def run(s, cap, prune, jobs=4):
    base = f"{g.nv} {g.ne} {' '.join(map(str,g.src))} {' '.join(map(str,g.tgt))} {s} {cap!r} {prune}"
    ps = [sp.Popen([FAST], stdin=sp.PIPE, stdout=sp.PIPE, text=True) for _ in range(jobs)]
    for k,p in enumerate(ps):
        p.stdin.write(f"{base} {k} {jobs}\n"); p.stdin.close()
    outs = [p.stdout.read() for p in ps]
    cnt = 0; res = []
    for o in outs:
        for line in o.splitlines():
            if line.startswith("COUNT"): cnt += int(line.split()[1]); continue
            if not line.strip(): continue
            head,*rest = line[2:].split("|")
            phi = tuple(int(x) for x in head.split())
            emap = tuple(tuple(int(x) for x in c.split()[1:]) for c in rest[:g.ne])
            assert is_irreducible_masks(g.ne, emap) and is_train_track(g.ne, emap)
            if is_homotopy_equiv(pi, phi, emap):
                res.append((phi, emap, perron_float(trans_matrix(g.ne, emap))))
    return cnt, res
if __name__ == "__main__":
    cap = float(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3]); prune = int(sys.argv[4])
    for s in range(lo, hi+1):
        t = time.time()
        cnt, res = run(s, cap, prune)
        print(f"s={s} count={cnt} valid_below_cap={len(res)} ({time.time()-t:.1f}s)", flush=True)
        for phi, e, l in sorted(res, key=lambda r: r[2]):
            print(f"   {l:.10f} phi={phi} emap={e}", flush=True)
