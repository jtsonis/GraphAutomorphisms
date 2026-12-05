#!/usr/bin/env python3
"""Run decide2.py over the rank-4 core graphs not yet decided in results/search_log.csv,
smallest edge count first, with a per-graph time limit. Stops at the first counterexample
unless --no-stop.
Usage: python3 run_rank4_decide2.py [--jobs J] [--limit SECONDS] [--no-stop]"""
import argparse, csv, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_search import graphs_of_rank
ap = argparse.ArgumentParser()
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--limit", type=int, default=1800)
ap.add_argument("--no-stop", action="store_true", help="keep going after a counterexample")
ap.add_argument("--reverse", action="store_true", help="largest graphs first (for a second, parallel run)")
a = ap.parse_args()
R = os.path.join(HERE, "..", "results")
def decided():
    """graphs already decided (complete) or attempted (timeouts are logged in the .out files)"""
    done = set()
    for f in ("search_log.csv", "search_log_2.csv"):
        p = os.path.join(R, f)
        if os.path.exists(p):
            done |= {r["graph"] for r in csv.DictReader(open(p)) if r["complete"] == "True"}
    for f in os.listdir(R):
        if f.startswith("rank4_decide2") and f.endswith(".out"):
            for l in open(os.path.join(R, f)):
                if l.startswith("=> "):
                    done.add(l.split()[1].rstrip(":"))
    return done


done = decided()
gs = sorted((g for g in graphs_of_rank(4) if g.name not in done), key=lambda g: (g.ne, g.name),
            reverse=a.reverse)
print(f"{len(gs)} rank-4 graphs to decide", flush=True)
for g in gs:
    if g.name in decided():  # a parallel run may have taken it
        continue
    spec = f"{g.nv}; " + " ".join(f"{s}-{t}" for s, t in zip(g.src, g.tgt))
    try:
        out = subprocess.run([sys.executable, os.path.join(HERE, "decide2.py"), spec, "--name", g.name,
                              "--jobs", str(a.jobs)], capture_output=True, text=True, timeout=a.limit).stdout
    except subprocess.TimeoutExpired:
        print(f"=> {g.name}: TIMEOUT after {a.limit}s (undecided)", flush=True)
        continue
    lines = [l for l in out.splitlines() if l.startswith("=>") or l.startswith("COUNTEREXAMPLE")]
    print("\n".join(lines) if lines else f"=> {g.name}: no verdict line\n{out[-500:]}", flush=True)
    if any(l.startswith("COUNTEREXAMPLE") for l in lines) and not a.no_stop:
        print("STOP: counterexample found", flush=True)
        break
