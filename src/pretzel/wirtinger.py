"""Oriented arcs of the full pretzel diagram; one relator per undercrossing."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Diagram:
    crossings: tuple  # (over arc, downward incoming under arc, outgoing under arc, conjugation)
    bridges: tuple  # left top arcs in cyclic order


def diagram(boxes):
    if all(n % 2 for n in boxes) and len(boxes) % 2:
        signs = [1] * len(boxes)
    elif all(n % 2 for n in boxes[:-1]) and not boxes[-1] % 2:
        signs = [(-1) ** i for i in range(len(boxes))]
        if len(boxes) % 2 == 0:
            raise ValueError("this diagram generator covers Types 1 and 2")
    else:
        raise ValueError("rotate the unique even box to the end")
    parent = list(range(len(boxes)))
    records, bottoms = [], []

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, n in enumerate(boxes):
        j = (i + 1) % len(boxes)
        left, right = (i, signs[i]), (j, -signs[j])
        for _ in range(abs(n)):
            over, under = (left, right) if n > 0 else (right, left)
            new_arc = len(parent)
            parent.append(new_arc)
            records.append((over[0], under[0], new_arc, over[1] if n > 0 else -over[1]))
            next_under = (new_arc, under[1])
            left, right = (next_under, over) if n > 0 else (over, next_under)
        bottoms.append((left, right))
    for i, (_, (end, sign)) in enumerate(bottoms):
        start, other = bottoms[(i + 1) % len(boxes)][0]
        assert other == -sign
        parent[root(end)] = root(start)
    keys = sorted({root(i) for i in range(len(parent))})
    assert len(keys) == len(records)
    index = {k: j for j, k in enumerate(keys)}
    arc = [index[root(i)] for i in range(len(parent))]
    return Diagram(
        tuple((arc[o], arc[a], arc[b], k) for o, a, b, k in records),
        tuple(arc[: len(boxes)]),
    )


def nullspace(rows, q):
    rows = [[v % q for v in row] for row in rows]
    n = len(rows[0])
    pivots = []
    for j in range(n):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        inv = pow(rows[k][j], -1, q)
        rows[k] = [x * inv % q for x in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[j]:
                factor = row[j]
                rows[i] = [(x - factor * y) % q for x, y in zip(row, rows[k])]
        pivots.append(j)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [int(i == j) for i in range(n)]
            for k, p in enumerate(pivots):
                v[p] = -rows[k][j] % q
            out.append(v)
    return out


def color_basis(link, q, eigen):
    n = len(link.crossings)
    rows = []
    for o, i, j, k in link.crossings:
        a = pow(eigen, k, q)
        row = [0] * n
        row[o] += 1 - a
        row[i] += a
        row[j] -= 1
        rows.append(row)
    pin = [0] * n
    pin[link.bridges[0]] = 1
    return nullspace([*rows, pin], q)


def deck(v, k, q, eigen):
    """In the binary case bits encode 1, w in F4 and eigen=2 represents w."""
    if q == 2 and eigen == 2:
        for _ in range(k % 3):
            v = (v << 1) ^ (7 if v & 2 else 0)
        return v
    return v * pow(eigen, k, q) % q


def conjugate_color(over, under, k, q, eigen):
    if q == 2 and eigen == 2:
        return over ^ deck(over ^ under, k, q, eigen)
    return (over + deck(under - over, k, q, eigen)) % q


def extend_colors(link, top, q, eigen):
    colors = dict(zip(link.bridges, top))
    if any(colors[a] != v for a, v in zip(link.bridges, top)):
        raise ValueError("bridge identification")
    for o, i, j, k in link.crossings:
        new = conjugate_color(colors[o], colors[i], k, q, eigen)
        if j in colors and colors[j] != new:
            raise ValueError("bottom closure")
        colors[j] = new
    return [colors[i] for i in range(len(link.crossings))]
