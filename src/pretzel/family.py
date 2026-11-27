"""Combinatorics, characters and the integral star plumbing."""

from itertools import permutations, product
from math import prod

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


def family(m, order="main"):
    return {
        "main": (3, -5, m, -3, 5, -m, 4),
        "companion": (3, 5, m, -3, -5, -m, 4),
        "ribbon": (3, -3, 5, -5, m, -m, 4),
        "nested": (3, 5, m, -m, -5, -3, 4),
    }[order]


def crossings(boxes):
    odd = boxes[:-1]
    spans = {a: sorted((odd.index(a), odd.index(-a))) for a in odd if a > 0}
    return [
        (a, b)
        for a, (i, j) in sorted(spans.items())
        for b, (k, end) in sorted(spans.items())
        if a < b and (i < k < j < end or k < i < end < j)
    ]


def ribbon_pairs(word):
    stack, pairs = [], []
    for i, entry in enumerate(word):
        if stack and word[stack[-1]] == -entry:
            pairs.append((stack.pop(), i))
        else:
            stack.append(i)
    return None if stack else sorted(pairs)


def ribbon_word(word):
    return ribbon_pairs(word) is not None


def classify(m):
    if m < 7 or m % 2 == 0:
        raise ValueError("requires distinct odd magnitudes 3, 5, m >= 7")
    rows = []
    for word in sorted(permutations((3, -3, 5, -5, m, -m))):
        if word > word[::-1]:
            continue
        pairs = crossings((*word, 4))
        ribbon = ribbon_word(word)
        assert ribbon == (not pairs)
        rows.append(
            dict(
                word=word,
                crossing_pairs=pairs,
                ribbon=ribbon,
                fibered=all(x * y < 0 for x, y in zip(word, word[1:])),
            )
        )
    return rows


def smith(boxes):
    n = len(boxes)
    mat = sp.diag(*boxes, 0)
    for i in range(n):
        mat[i, n] = mat[n, i] = 1
    diag = smith_normal_form(mat, domain=sp.ZZ).diagonal()
    factors = [abs(int(x)) for x in diag if abs(x) != 1]
    assert prod(factors) == abs(mat.det())
    return factors


def jump_colors(boxes, jumps, q):
    """Top bridge colors; jumps are right minus left, including the even box."""
    if (
        len(jumps) != len(boxes)
        or sum(jumps) % q
        or any(n * d % q for n, d in zip(boxes, jumps))
    ):
        raise ValueError("incompatible Fox coloring")
    colors = [0]
    for d in jumps[:-1]:
        colors.append((colors[-1] + d) % q)
    return tuple(colors)


def single_colors(boxes, active, q):
    i, j = boxes.index(active), boxes.index(-active)
    left, right = sorted((i, j))
    jumps = [int(k == left) - int(k == right) for k in range(len(boxes))]
    return jump_colors(boxes, jumps, q)


def active_lines(boxes, q):
    slots = [i for i, n in enumerate(boxes) if n % q == 0]
    for head in product(range(q), repeat=len(slots) - 1):
        vals = (*head, -sum(head) % q)
        if next((v for v in vals if v), None) != 1:
            continue
        jumps = [0] * len(boxes)
        for i, v in zip(slots, vals):
            jumps[i] = v
        yield vals, jump_colors(boxes, jumps, q)
