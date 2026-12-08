"""Exact maximum nonempty subrectangle of a diagonally weighted permutation.

rows[j] is the row of the permutation entry in column j; weights[j] is
the entry, equal to D[rows[j], rows[j]]. Integer and Fraction inputs are exact.
Returns (sum, first_row, last_row, first_column, last_column), inclusive.
"""

from itertools import permutations, product
from random import Random


def atom(v):
    m = max(0, v)
    return v, m, m, m


def join(left, right):
    x, xp, xs, xb = left
    y, yp, ys, yb = right
    return x + y, max(xp, x + yp), max(ys, xs + y), max(xb, yb, xs + yp)


def compress(tokens, a, b, h):
    result = []
    fixed = None
    for token in tokens:
        if len(token) == 4:
            item = token
        else:
            r, w = token
            if a + h - 1 <= r <= b:
                item = atom(w)
            elif r < a or b + h - 1 < r:
                item = atom(0)
            else:
                if fixed is not None:
                    result.append(fixed)
                    fixed = None
                result.append(token)
                continue
        fixed = item if fixed is None else join(fixed, item)
    if fixed is not None:
        result.append(fixed)
    return result


def maximum_rectangle(rows, weights):
    n = len(rows)
    if not n or len(weights) != n or sorted(rows) != list(range(n)):
        raise ValueError("Supply a nonempty permutation and one weight per column.")
    if n == 1:
        return weights[0], 0, 0, 0, 0
    points = list(zip(rows, weights))
    upper = 1 << (n - 1).bit_length()

    def search(tokens, a, b, size):
        if size == 1:
            summary = atom(0)
            for token in tokens:
                if len(token) == 2:
                    r, w = token
                    token = atom(w if a <= r <= b else 0)
                summary = join(summary, token)
            return summary[3], a, b
        h = size // 2
        return max(search(compress(tokens, u, v, h), u, v, h)
                   for u in (a, a + h) for v in (b, b + h))

    largest, a, b = search(points, 0, 0, upper)
    if largest == 0:
        # An off-permutation cell is a nonempty rectangle of weight zero.
        return 0, (rows[0] + 1) % n, (rows[0] + 1) % n, 0, 0
    b = min(b, n - 1)
    running, start = 0, 0
    for j, (r, weight) in enumerate(points):
        if running <= 0:
            running, start = 0, j
        if a <= r <= b:
            running += weight
        if running == largest:
            return largest, a, b, start, j
    raise ArithmeticError("Failed to reconstruct the maximizing interval.")


def check(rows, weights):
    n = len(rows)
    def direct(a, b, i, j):
        return sum(weights[c] for c in range(i, j+1) if a <= rows[c] <= b)
    score, a, b, i, j = maximum_rectangle(rows, weights)
    assert 0 <= a <= b < n and 0 <= i <= j < n
    assert direct(a, b, i, j) == score
    expected = max(direct(u, v, x, y) for u in range(n) for v in range(u, n)
                   for x in range(n) for y in range(x, n))
    assert score == expected


if __name__ == "__main__":
    count = 0
    for n in range(1, 4):
        for rows in permutations(range(n)):
            for weights in product((-1, 0, 1), repeat=n):
                check(rows, weights)
                count += 1
    rng = Random(136421)
    for n in range(4, 15):
        for trial in range(20):
            rows = list(range(n))
            rng.shuffle(rows)
            check(rows, [rng.randint(-15, 15) for _ in rows])
            count += 1
    print(f"{count} signed instances agree with exhaustive search, including coordinates.")
