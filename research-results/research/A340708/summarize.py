"""Combine finished graph6 partitions and the deletion-contraction bounds."""
from collections import defaultdict
from pathlib import Path
import argparse
import csv

HERE = Path(__file__).resolve().parent


def read_partitions(paths):
    by_m = defaultdict(list)
    for path in paths:
        lower, upper = map(int, path.name.split("-")[1:])
        for n in range(4, 2 * upper // 3 + 1):
            if max(lower, (3*n+1)//2) > min(upper, n*(n-1)//2):
                continue
            with (path / f"n{n}.tsv").open() as data:
                for row in csv.reader(data, delimiter="\t"):
                    m, count, high = map(int, row[:3])
                    assert lower <= m <= upper
                    records = [(int(row[j]), row[j+1], int(row[j+2]), int(row[j+3]))
                               for j in (3,7,11)]
                    by_m[m].append((count,high,*records))
    return by_m


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("partitions", nargs="+")
    args = parser.parse_args()
    data = read_partitions([HERE / p for p in args.partitions])
    # A connected graph with 0 or 1 edge has at most one spanning tree.
    tree_bound = [1,1]
    print("m    graphs   high        reduced-bound      simple-tree-max      all-tree-bound      denominator    numerator")
    for m in range(2, max(data)+1):
        rows = data.get(m, [])
        n = sum(x[0] for x in rows)
        h = sum(x[1] for x in rows)
        t, d, f = [max((x[j][0] for x in rows), default=0) for j in (2,3,4)]
        exceptional = tree_bound[-1] + tree_bound[-2]
        tree_bound.append(max(exceptional,t))
        print(f"{m:2} {n:10} {h:6} {exceptional:18} {t:20} {tree_bound[-1]:19} {d:16} {f:12}")
