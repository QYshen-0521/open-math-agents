"""Check the least smaller prime in each Goldbach pair on the 26 certified classes."""
from collections import Counter
from math import isqrt
from pathlib import Path
import json
import re

def survey(bound, classes):
    prime = bytearray(b"\1") * (bound + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((bound-p*p)//p+1)
    primes = [i for i, flag in enumerate(prime) if flag]
    histogram = Counter()
    first = {}
    covered = 0
    for r in classes:
        for n in range(r, bound + 1, 2730):
            p = next((p for p in primes if 2*p<=n and prime[n-p]), None)
            if p is None:
                raise ValueError(f"no ordinary Goldbach pair for {n}")
            histogram[p] += 1
            first[p] = min(first.get(p,n),n)
            covered += 1
    worst = max(histogram)
    n = first[worst]
    assert prime[worst] and prime[n-worst] and all(not prime[n-p] for p in primes if p<worst)
    assert covered == sum((bound-r)//2730+1 for r in classes if r<=bound)
    return dict(bound=bound, modulus=2730, residues=classes, checked=covered,
                largestLeastPrime=worst, firstAttaining=n, partner=n-worst,
                timesAttained=histogram[worst], countsByLeastPrime=dict(sorted(histogram.items())))

if __name__=="__main__":
    d=Path(__file__).resolve().parent
    lean=(d/'../../desktop/check/reductions/oeis-a241927.R3.lean').resolve()
    if not lean.exists():
        lean=d.parent/'verified-fork/reductions/oeis-a241927.R3.lean'
    raw=lean.read_text(encoding="utf8")
    match=re.search(r"private def classes : List ℕ := \[([^\]]+)\]", raw)
    classes=list(map(int,match[1].split(",")))
    assert len(set(classes))==26 and all(i%2==0 for i in classes)
    data=survey(8_000_000,classes)
    (d/"class-scan.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print({k:v for k,v in data.items() if k not in {"residues","countsByLeastPrime"}})
