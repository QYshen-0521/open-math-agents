"""Check every reported record by two exact integer Laplacian minors."""
from collections import defaultdict
from pathlib import Path
import math
import sys


def determinant(matrix):
    """Fraction-free Bareiss elimination for positive definite principal minors."""
    a = [row.copy() for row in matrix]
    previous = 1
    for k in range(len(a) - 1):
        pivot = a[k][k]
        if pivot == 0:
            raise ValueError("Network is disconnected")
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(num, previous)
                assert remainder == 0
        previous = pivot
    return a[-1][-1] if a else 1


def check(line):
    kind, value, n, u, v, *pairs = line.split()
    n, u, v = map(int, (n, u, v))
    assert 0 <= u < v < n
    edges = [tuple(map(int, pair.split(","))) for pair in pairs]
    assert len(edges) == len(set(edges))
    lap = [[0] * n for _ in range(n)]
    for a, b in edges:
        assert 0 <= a < b < n
        lap[a][a] += 1
        lap[b][b] += 1
        lap[a][b] -= 1
        lap[b][a] -= 1

    def minor(excluded):
        ids = [i for i in range(n) if i not in excluded]
        return determinant([[lap[i][j] for j in ids] for i in ids])

    trees, forests = minor({u}), minor({u, v})
    assert trees > 0 and forests > 0
    g = math.gcd(forests, trees)
    num, den = forests // g, trees // g
    assert {"T": trees, "N": num, "D": den}[kind] == int(value)
    return len(edges), kind, int(value), (n, u, v, num, den, edges)


if __name__ == "__main__":
    best = defaultdict(dict)
    paths = sorted(Path(__file__).parent.glob("result-*.txt"))
    total = 0
    for path in paths:
        for row in path.read_text().splitlines():
            if not row:
                continue
            m, kind, value, example = check(row)
            total += 1
            if kind not in best[m] or value > best[m][kind][0]:
                best[m][kind] = value, example
    print(f"Checked {total} reports from {len(paths)} search runs.")
    for m, items in sorted(best.items()):
        print(m, {k: pair[0] for k, pair in sorted(items.items())})
        if "--examples" in sys.argv:
            for k, (_, witness) in sorted(items.items()):
                print(k, witness)
