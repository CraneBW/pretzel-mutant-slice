"""Finite witnesses for the two geometric sign criteria and rational root counts."""

from itertools import product

from sympy import Poly, QQ, Rational, Symbol

from .family import active_lines, crossings
from .formula import coefficients


def witnesses(boxes, q):
    """One witness for each plane in the 3-dimensional character space."""
    odd = boxes[:-1]
    greatest = max(odd)
    i, j = odd.index(greatest), odd.index(-greatest)
    lines = list(active_lines(boxes, q))
    pairs = crossings(boxes)
    slots = [k for k, n in enumerate(boxes) if n % q == 0]
    if len(slots) != 4 or any(k == 6 for k in slots) or not pairs:
        raise ValueError("requires four active odd boxes and an interlacing")
    out = []
    for normal in product(range(q), repeat=3):
        if next((v for v in normal if v), None) != 1:
            continue
        for ds, x in lines:
            if sum(a * b for a, b in zip(normal, ds[:3])) % q:
                continue
            support = [abs(odd[k]) for k, d in zip(slots, ds) if d]
            if len(set(support)) == 1 and any(support[0] in edge for edge in pairs):
                reason = "single-crossed"
            elif (
                len(support) % 2 == 0
                and (x[i] + x[i + 1] - x[j] - x[j + 1]) % q
                and greatest % q == 0
                and greatest > q
            ):
                reason = "different-midpoints"
            else:
                continue
            out.append(dict(plane=normal, jumps=ds, colors=x, reason=reason))
            break
        else:
            raise ArithmeticError("a character plane lacks a sign witness")
    return out


def rational_circle(poly):
    """Count distinct odd-multiplicity roots in -2 < t+1/t < 2 using Sturm."""
    coeffs = coefficients(poly)
    if any(len(c) > 1 for c in coeffs) or coeffs != coeffs[::-1] or poly.degree() % 2:
        raise ValueError(
            "requires a real rational palindromic polynomial of even degree"
        )
    x = Symbol("x")
    half = poly.degree() // 2
    values = [QQ.convert(Rational(c[0])) if c else QQ.zero for c in coeffs]
    centered = Poly(values[half], x, domain=QQ)
    prev, cur = Poly(2, x, domain=QQ), Poly(x, x, domain=QQ)
    for j in range(1, half + 1):
        centered += cur.mul_ground(values[half + j])
        prev, cur = cur, Poly(x, x, domain=QQ) * cur - prev
    count = 0
    for factor, multiplicity in centered.sqf_list()[1]:
        if multiplicity % 2:
            for endpoint in (-2, 2):
                if factor.eval(endpoint) == 0:
                    factor = factor.exquo(Poly(x - endpoint, x, domain=QQ))
            count += int(factor.count_roots(-2, 2))
    return count


def real_five_witness(poly):
    """Exact signs at two rational values of x=t+t^-1 in the identity embedding."""
    from fractions import Fraction

    def sign(a, b):
        # a + b sqrt(5); multiplication by its conjugate resolves opposite signs.
        if not a or not b or (a > 0) == (b > 0):
            return (a + b > 0) - (a + b < 0)
        norm = a * a - 5 * b * b
        return ((a > 0) - (a < 0)) * ((norm > 0) - (norm < 0))

    cs = coefficients(poly)
    if cs != cs[::-1] or len(cs) % 2 != 1:
        raise ValueError("requires a real palindromic polynomial")
    exact = []
    for vec in cs[len(cs) // 2 :]:
        a, b, c, d = [Fraction(v) for v in vec] + [Fraction(0)] * (4 - len(vec))
        assert b == 0 and c == d
        exact.append((a - c / 2, -c / 2))
    seen, points = set(), {}
    for den in range(1, 257):
        for num in range(-2 * den, 2 * den + 1):
            x = Fraction(num, den)
            if x in seen:
                continue
            seen.add(x)
            a, b = exact[0]
            prev, cur = 2, x
            for p, r in exact[1:]:
                a, b = a + p * cur, b + r * cur
                prev, cur = cur, x * cur - prev
            s = sign(a, b)
            if s:
                points.setdefault(s, str(x))
            if len(points) == 2:
                return [points[-1], points[1]]
    raise ValueError("no pair found on the declared exact search grid")
