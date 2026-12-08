"""Independent evaluation tests for the polynomial expansion and its parametrizations."""
from itertools import product
from math import prod
from random import Random
from normalize import branch_polynomial, encode_row, systems


def decode_row(mode, x):
    u, v, w, t = x
    if mode == 0:
        return 0, 0, u-v
    if mode == 1:
        return 1+u, (1+u)*v, v
    return 1+u+v, (1+u+v)*w+u, 1+w+t


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


rng = Random(156457)
row_checks = branch_checks = 0
for a, l in product(range(13), range(-7, 15)):
    for r in range(1+a*l):
        mode, x = encode_row(a, r, l)
        assert min(x) >= 0 and decode_row(mode, x) == (a, r, l)
        row_checks += 1
for n in range(6):
    for _ in range(3):
        values = lambda: [rng.randint(-6, 6) for _ in range(rng.randrange(n+3))]
        c, kw = rng.randint(-6, 6), rng.randint(-6, 6)
        rw, lw = values(), values()
        rows = [(rng.randint(-6, 6), values()) for _ in range(n)]
        for branch, poly in systems(c, kw, rw, lw, rows):
            assert all(0 <= len(key) <= 2 for key in poly)
            z = [rng.randrange(8) for _ in range(4*n+1)]
            triples = [decode_row(mode, z[4*i:4*i+4]) for i, mode in enumerate(branch)]
            a, r, l = [[v[i] for v in triples] for i in range(3)]
            assert all(0 <= ri <= ai*li for ai, ri, li in triples)
            observed = sum(coef*prod(z[i] for i in monomial) for monomial, coef in poly.items())
            expected = c + kw*(sum(a)+z[-1]) + dot(rw, r) + dot(lw, l)
            expected -= sum(ai*(o+dot(row, l)) for ai, (o, row) in zip(a, rows))
            assert observed == expected
            branch_checks += 1
print(f"row_round_trips={row_checks} ordinary_polynomial_evaluations={branch_checks}")
