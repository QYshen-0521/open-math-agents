"""Test the two-moment spanning-tree cutoff exactly for graphical degree lists."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json


def degree_lists(n, remaining, count, cap):
    if count == 0:
        if not remaining:
            yield ()
        return
    for degree in range(3, min(n - 1, cap) + 1):
        rest = remaining - degree
        if 3 * (count - 1) <= rest <= degree * (count - 1):
            for tail in degree_lists(n, rest, count - 1, degree):
                yield (degree, *tail)


def is_graphical(ds):
    return all(sum(ds[:j]) <= j * (j - 1) + sum(min(j, d) for d in ds[j:])
               for j in range(1, len(ds) + 1)) and sum(ds) % 2 == 0


def below_tree_cutoff(ds, cutoff):
    n, s = len(ds), sum(ds)
    r = n - 1
    delta = r * (s + sum(d*d for d in ds)) - s*s
    precision = 10_000
    low = isqrt(delta * precision**2 // (r - 1))
    return ((precision*s-low)**(r-1) * (precision*s+(r-1)*low)
            < n * (cutoff+1) * (precision*r)**r)


def main():
    rows = []
    for edges, cutoff in [(19, 22233), (20, 39918)]:
        fully_pruned = []
        for n in range(7, 2 * edges // 3 + 1):
            counts = Counter(below_tree_cutoff(d, cutoff) for d in
                             degree_lists(n, 2*edges, n, n-1) if is_graphical(d))
            rows.append(dict(edges=edges, order=n, degree_lists=sum(counts.values()),
                             pruned=counts[True], remaining=counts[False]))
            if counts and not counts[False]:
                fully_pruned.append(n)
        assert fully_pruned == [7, 8, 9]
        a = Fraction(2*edges, 8)
        qmin = {19: 200, 20: 220}[edges]
        w = 3*(qmin/a**2-8) / (2*(1+2*9/a))
        assert a**8 / (9*(1+w+w*w/2)) < cutoff

    z = Fraction(19, 48)
    assert 1+z+z*z/(2*(1-z/3)) < Fraction(3, 2)
    assert 3*4**9 < 20*39918
    output = Path(__file__).with_name('spectral-counts.json')
    output.write_text(json.dumps(rows, indent=2)+'\n', encoding='utf8')
    for row in rows:
        print(row['edges'], row['order'], row['pruned'], '/', row['degree_lists'])


if __name__ == '__main__':
    main()
