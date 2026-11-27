"""Binary characters and linking of the three-fold cover with even end box 4."""

from itertools import combinations, product

from .wirtinger import deck


def three_colors(boxes, a, b):
    if sum(n % 3 == 0 for n in boxes) != 2 or boxes[-1] != 4:
        raise ValueError("requires the two resonant boxes +3,-3 and even end 4")
    colors = [0]
    for n in boxes[:-1]:
        colors.append(colors[-1] ^ (a if n == 3 else b if n == -3 else 0))
    return colors


def trace_vector(x):
    return tuple(deck(x, i, 2, 2) >> 1 for i in range(3))


def trace_pair(x, y):
    return sum(a * b for a, b in zip(trace_vector(x), trace_vector(y))) % 2


def linking(x, y):
    """Twice the linking in dual coordinates indexed by all resonant boxes."""
    last_x = last_y = base = 0
    if len(x) != len(y):
        raise ValueError("linking arguments must have the same dimension")
    for a, b in zip(x, y):
        base ^= trace_pair(a, b)
        last_x ^= a
        last_y ^= b
    return base ^ trace_pair(last_x, last_y)


def isotropic(a, b):
    return linking((a, b), (deck(a, 1, 2, 2), deck(b, 1, 2, 2))) == 0


def metabolizers(resonant):
    """Enumerate F4 RREF bases for all invariant maximal isotropic subspaces."""
    if resonant not in (2, 4):
        raise ValueError("the 3,5,m family has two or four resonant odd boxes")
    rank = resonant // 2
    out = []
    for pivots in combinations(range(resonant), rank):
        cells = [
            (r, k)
            for r, j in enumerate(pivots)
            for k in range(j + 1, resonant)
            if k not in pivots
        ]
        for free in product(range(4), repeat=len(cells)):
            rows = [[int(p == k) for k in range(resonant)] for p in pivots]
            for (r, k), val in zip(cells, free):
                rows[r][k] = val
            basis = [*rows, *([deck(a, 1, 2, 2) for a in row] for row in rows)]
            if all(linking(x, y) == 0 for x in basis for y in basis):
                out.append(rows)
    return out
