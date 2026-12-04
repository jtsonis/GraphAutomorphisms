#!/bin/sh
# Resume the full search (skips graphs already decided). Rank 2-3 with a long per-graph cap,
# then rank 4.
cd "$(dirname "$0")"
python3 run_search.py 2 3 --jobs 4 --skip-complete --max-seconds 5400
python3 run_search.py 4 --jobs 4 --skip-complete --max-seconds 900
echo "ALL DONE"
