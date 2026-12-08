"""Expand one branch of MO 156457 into an ordinary quadratic over the naturals."""
from itertools import product


def add(target, source, multiplier=1):
    for monomial, coefficient in source.items():
        target[monomial] = target.get(monomial, 0) + multiplier * coefficient
        if target[monomial] == 0:
            del target[monomial]


def multiply(left, right):
    result = {}
    for u, a in left.items():
        for v, b in right.items():
            variables = tuple(sorted(u + v))
            if len(variables) > 2:
                raise ValueError("A branch exceeded degree two")
            add(result, {variables: a * b})
    return result


def linear(constant, *indices):
    result = {(): constant} if constant else {}
    for index, coefficient in indices:
        add(result, {(index,): coefficient})
    return result


def branch_polynomial(constant, k_weight, r_weights, l_weights, rows, branch):
    """Rows contain (affine constant, list of l coefficients). Use signed integers.

    Variable indices 4*i through 4*i+3 are the parameters for row i.
    The final variable at 4*len(rows) is the nonnegative slack in k.
    Keys of the result are empty, single-index, or two-index tuples.
    """
    if len(branch) != len(rows):
        raise ValueError("One branch choice is required per row")
    a, r, l = [], [], []
    for i, kind in enumerate(branch):
        u, v, w, t = range(4*i, 4*i+4)
        if kind == 0:
            a.append({})
            r.append({})
            l.append(linear(0, (u, 1), (v, -1)))
        elif kind == 1:
            a.append(linear(1, (u, 1)))
            l.append(linear(0, (v, 1)))
            r.append(multiply(a[-1], l[-1]))
        elif kind == 2:
            a.append(linear(1, (u, 1), (v, 1)))
            l.append(linear(1, (w, 1), (t, 1)))
            term = multiply(a[-1], linear(0, (w, 1)))
            add(term, linear(0, (u, 1)))
            r.append(term)
        else:
            raise ValueError("Unknown row branch")
    result = linear(constant, (4*len(rows), k_weight))
    for ai in a:
        add(result, ai, k_weight)
    for weights, values in [(r_weights, r), (l_weights, l)]:
        for coef, value in zip(weights, values):
            add(result, value, coef)
    for ai, (offset, weights) in zip(a, rows):
        affine = linear(offset)
        for coef, value in zip(weights, l):
            add(affine, value, coef)
        add(result, multiply(ai, affine), -1)
    return result


def systems(constant, k_weight, r_weights, l_weights, rows):
    """Yield all 3**n finite branch choices and their ordinary polynomials."""
    for choices in product(range(3), repeat=len(rows)):
        yield choices, branch_polynomial(constant, k_weight, r_weights, l_weights, rows, choices)


def encode_row(a, r, l):
    """Map a feasible row to a branch and its four natural parameters."""
    if a < 0 or r < 0 or r > a*l:
        raise ValueError("Infeasible row")
    if a == 0:
        return 0, (max(l, 0), max(-l, 0), 0, 0)
    if r == a*l:
        return 1, (a-1, l, 0, 0)
    quotient, remainder = divmod(r, a)
    return 2, (remainder, a-1-remainder, quotient, l-1-quotient)
