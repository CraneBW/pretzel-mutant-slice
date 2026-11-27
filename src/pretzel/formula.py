"""Closed two-fold formulas over Q(zeta_q)[t], in the HKL unit class."""

from functools import lru_cache
from math import prod

from sympy import QQ, isprime


@lru_cache(maxsize=32)
def ring(q):
    if not isprime(q):
        raise ValueError("a prime is required")
    field = QQ.cyclotomic_field(q)
    poly = field.poly_ring("t")
    return poly.gens[0], poly.convert(field.unit, field)


def normalized(poly):
    if not poly:
        raise ValueError("zero polynomial")
    (t,) = poly.ring.gens
    lo = min(i for (i,) in poly)
    return poly.exquo(t**lo).monic()


def coefficients(poly):
    """Coefficient vectors in increasing t and zeta powers (rational strings)."""
    return [
        [str(x) for x in reversed(poly.get((i,), poly.ring.domain.zero).to_list())]
        for i in range(poly.degree() + 1)
    ]


def single_polynomial(boxes, active, q):
    """The scalar formula for a unit jump between one opposite pair."""
    if q == 2:
        raise ValueError("two-fold formula requires an odd prime")
    t, z = ring(q)
    i, j = sorted((boxes.index(active), boxes.index(-active)))
    if active % q or boxes[-1] % 2 or boxes[-1] == 0:
        raise ValueError("incompatible pair or end box")
    mags = sorted(abs(n) for n in boxes[:-1] if n > 0)
    p = prod(1 - t**a for a in mags)
    g = p.exquo((1 - t) ** 2 * (1 - z * t) * (1 - z ** (q - 1) * t))
    gr = 0 * t
    for n in boxes[i + 1 : j]:
        a = abs(n)
        num = g * (1 - t ** ((a - 1) // 2)) * (1 - t ** ((a + 1) // 2))
        gr += (1 if n > 0 else -1) * num.exquo((1 - t) * (1 - t**a))
    h = 2 - z - z ** (q - 1)
    c = boxes[-1] // 2
    return normalized(
        g * g + c * h * (1 + t) * g * gr + c * c * h * (1 - t) ** 2 * gr * gr
    )


def _mul(a, b):
    return (
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    )


def closed_polynomial(boxes, colors, q):
    """Arbitrary jump-zero character, including multi-box characters at q | m."""
    if q == 2:
        raise ValueError("two-fold formula requires an odd prime")
    t, z = ring(q)
    odd, even = boxes[:-1], boxes[-1]
    if (
        len(odd) != 6
        or len(colors) != 7
        or even % 2
        or not even
        or sorted(odd) != sorted(-x for x in odd)
        or any(a % 2 == 0 for a in odd)
        or any(
            n * (y - x) % q for n, x, y in zip(boxes, colors, (*colors[1:], colors[0]))
        )
        or (colors[-1] - colors[0]) % q
    ):
        raise ValueError("requires three opposite odd pairs and a compatible coloring")
    if len({v % q for v in colors}) == 1:
        raise ValueError("the zero character uses a different HKL normalization")
    roots = [z**i for i in range(q)]
    c = even // 2
    p = prod(1 - t**a for a in odd if a > 0)
    v = colors[0]
    mat = [
        -4 * t * p,
        -2 * p * (t + 1) * roots[v % q],
        -2 * p * (t + 1) * t * roots[-v % q],
        -4 * t * p,
    ]
    denominator = 4 + 0 * t
    for n, x, y in zip(odd, colors, colors[1:]):
        a = abs(n)
        sign = 1 if n > 0 else -1
        mid = ((x + y) * pow(2, -1, q)) % q
        d = (x - y) % q
        denominator *= (1 - roots[d] * t) * (1 - roots[-d % q] * t)
        left = (
            1 + t,
            roots[x % q] + roots[y % q],
            t * (roots[-x % q] + roots[-y % q]),
            1 + t,
        )
        off = -2 * t ** ((a - 1) // 2)
        right = (1 + t**a, off * roots[mid], t * off * roots[-mid % q], 1 + t**a)
        scale = sign * c * (1 - t) * p.exquo(1 - t**a)
        mat = [old + scale * new for old, new in zip(mat, _mul(left, right))]
    determinant = mat[0] * mat[3] - mat[1] * mat[2]
    return normalized(((1 - t) ** 2 * determinant).exquo(denominator))
