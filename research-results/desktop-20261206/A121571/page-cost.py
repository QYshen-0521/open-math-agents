"""Estimate a hypothetical tabulated run. pageRows itself has no explicit table."""
from math import isqrt
from pathlib import Path
import re
import sys

B, Q, K = 4096, 1417710524, 71
P = (Q+B-1)//B
primes = [p for p in range(7, 764) if all(p % d for d in range(2, isqrt(p)+1))]
updates = sum((P - p**4//240//B) * min(i, K) for i,p in enumerate(primes, 1))
log = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("PageBench-linux.log")
t = float(re.search(r"type checking took ([.0-9]+)s", log.read_text()).group(1))
print(f"primes={len(primes)}, pages={P}, last_length={Q%B}, counts_needed={8*P}")
print(f"dense_updates={P*K*len(primes)}, after dropping k>i and n<w//B: {updates}")
print(f"payload for one dense table (bytes)={(K+1)*P*B//8}")
print(f"synthetic {B} shifts in {t}s, projected hours for {updates} shifts: {updates*t/B/3600:.2f}")
print("This projection excludes indexing, intermediate storage, page counting and proof overhead.")
print("The benchmark uses one uniform row and has no OR with an existing destination.")
print("The projection is neither a runtime bound nor a timing of the full recurrence.")
