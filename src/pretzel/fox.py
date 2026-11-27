"""Full Fox minor, deterministic interpolation and certified integer lifting."""

from functools import lru_cache

from sympy import isprime

from .formula import normalized, ring
from .wirtinger import conjugate_color, deck


@lru_cache(maxsize=16)
def lifting_prime(q, rows):
    """Lucas–Lehmer proves primality. The coefficient l1 bound is 4**rows."""
    for e in (31, 61, 89, 107, 127, 521, 607, 1279, 2203):
        prime = (1 << e) - 1
        if prime <= 2 * 4**rows or (prime - 1) % q:
            continue
        assert isprime(e)
        s = 4
        for _ in range(e - 2):
            s = (s * s - 2) % prime
        assert s == 0
        for a in range(2, prime):
            root = pow(a, (prime - 1) // q, prime)
            if root != 1:
                assert pow(root, q, prime) == 1
                return prime, root
    raise ValueError("extend the certified lifting prime list for this crossing count")


def sparse_det(rows, prime):
    det = 1
    for j, row in enumerate(rows):
        pivot = min(
            (i for i in range(j, len(rows)) if rows[i].get(j)),
            key=lambda i: len(rows[i]),
            default=None,
        )
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], row
            det = -det
        row = rows[j]
        value = row.pop(j)
        det = det * value % prime
        inv = pow(value, -1, prime)
        for i in range(j + 1, len(rows)):
            other = rows[i]
            lead = other.pop(j, 0)
            if not lead:
                continue
            scale = lead * inv % prime
            for col, coeff in row.items():
                v = (other.get(col, 0) - scale * coeff) % prime
                if v:
                    other[col] = v
                else:
                    other.pop(col, None)
    return det


def fox_entries(link, colors, p, q, eigen, root, prime):
    """Delete the last crossing and the last arc. Entries are constant or linear."""
    n = len(link.crossings) - 1
    if not any(v != colors[0] for v in colors):
        raise ValueError("a nonzero character is required")
    if deck(1, p, q, eigen) != 1 or deck(1, 1, q, eigen) == 1:
        raise ValueError("wrong deck eigenvalue")
    rows = [{} for _ in range(n * p)]
    powers = [pow(root, i, prime) for i in range(q)]
    for r, (o, a, b, k) in enumerate(link.crossings):
        if conjugate_color(colors[o], colors[a], k, q, eigen) != colors[b]:
            raise ValueError("invalid character")
        if r == n:
            break
        for i in range(p):
            row = rows[r * p + i]

            def entry(arc, matrix_arc, sign):
                if arc == n:
                    return
                shift = matrix_arc is not None
                j = (i + int(shift)) % p
                power = int(shift and i + 1 == p)
                val = 1
                if shift:
                    v = deck(colors[matrix_arc], i, q, eigen)
                    character = v >> 1 if q == 2 and eigen == 2 else v
                    val = powers[character]
                key = (arc * p + j, power)
                row[key] = (row.get(key, 0) + sign * val) % prime

            if k == 1:
                entry(o, None, 1)
                entry(o, b, -1)
                entry(a, o, 1)
                entry(b, None, -1)
            else:
                entry(o, a, 1)
                entry(o, None, -1)
                entry(a, None, 1)
                entry(b, o, -1)
    return rows


def interpolate(values, prime):
    """Newton forward interpolation at 0,1,...,d (ascending coefficients)."""
    out = [0] * len(values)
    basis = [1]
    for i in range(len(out)):
        for j, b in enumerate(basis):
            out[j] = (out[j] + values[0] * b) % prime
        values = [(b - a) % prime for a, b in zip(values, values[1:])]
        inv = pow(i + 1, -1, prime)
        basis = [(a - i * b) * inv % prime for a, b in zip([0, *basis], [*basis, 0])]
    return out


def modular_minor(link, colors, p, q, eigen, root, prime):
    entries = fox_entries(link, colors, p, q, eigen, root, prime)
    values = []
    # Only the last row of each p-row block can contain t.
    for t in range(len(link.crossings)):
        rows = []
        for terms in entries:
            row = {}
            for (col, power), v in terms.items():
                row[col] = (row.get(col, 0) + v * (t if power else 1)) % prime
            rows.append({k: v for k, v in row.items() if v})
        values.append(sparse_det(rows, prime))
    return interpolate(values, prime)


def full_polynomial(link, colors, p, q, eigen):
    """Recover the actual cyclotomic minor, divide by (1-t)^2 and normalize."""
    bound = 4 ** (p * (len(link.crossings) - 1))
    prime, root = lifting_prime(q, p * (len(link.crossings) - 1))
    evaluations = [
        modular_minor(link, colors, p, q, eigen, pow(root, r, prime), prime)
        for r in range(1, q)
    ]
    t, _ = ring(q)
    field = t.ring.domain
    inv_q = pow(q, -1, prime)
    poly = 0 * t
    for i, samples in enumerate(zip(*evaluations)):
        coeff = []
        for j in range(q - 1):
            val = (
                sum(
                    v * (pow(root, (-j * r) % q, prime) - pow(root, r, prime))
                    for r, v in enumerate(samples, 1)
                )
                * inv_q
                % prime
            )
            if val > prime // 2:
                val -= prime
            assert abs(val) <= bound
            coeff.append(val)
        scalar = field.new([field.dom.convert(v) for v in reversed(coeff)])
        poly += t**i * field.convert(scalar)
    return normalized(poly.exquo((1 - t) ** 2))
