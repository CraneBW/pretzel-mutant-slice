"""Run with PYTHONPATH=src python -m pretzel.certify [--check] [--output DIR]."""

import argparse
import hashlib
import json
from itertools import product
from math import prod
from pathlib import Path

from .family import classify, family, jump_colors, ribbon_pairs, single_colors, smith
from .formula import (
    closed_polynomial,
    coefficients,
    normalized,
    ring,
    single_polynomial,
)
from .fox import full_polynomial
from .obstruction import rational_circle, real_five_witness, witnesses
from .triple import isotropic, metabolizers, three_colors
from .wirtinger import color_basis, diagram, extend_colors


def ribbon_root(boxes, q):
    t, z = ring(q)
    p = prod(1 - t**n for n in boxes[:-1] if n > 0)
    return normalized(p.exquo((1 - t) ** 2 * (1 - z * t) * (1 - z ** (q - 1) * t)))


def sample_rows():
    rows = []
    for m in (3, 5, 7, 9, 11, 13):
        for name in ("main", "companion", "ribbon", "nested"):
            for q in (3, 5):
                if m % q == 0:
                    continue
                boxes = family(m, name)
                x = single_colors(boxes, q, q)
                link = diagram(boxes)
                colors = extend_colors(link, x, q, -1)
                f = full_polynomial(link, colors, 2, q, -1)
                assert (
                    f
                    == closed_polynomial(boxes, x, q)
                    == single_polynomial(boxes, q, q)
                )
                rec = dict(
                    m=m,
                    order=name,
                    q=q,
                    colors=x,
                    crossings=len(colors),
                    polynomial=coefficients(f),
                )
                g = ribbon_root(boxes, q)
                if f == g * g:
                    rec["norm_half"] = coefficients(g)
                elif q == 3:
                    rec["odd_circle_pairs"] = rational_circle(f)
                    assert rec["odd_circle_pairs"] > 0
                else:
                    rec["minus_plus_trace_points"] = real_five_witness(f)
                if name in ("ribbon", "nested") or (name == "main" and m in (3, 5)):
                    assert "norm_half" in rec
                rows.append(rec)
    return rows


def paired_controls():
    rows = []
    for name, m, q in (
        ("main", 3, 3),
        ("main", 5, 5),
        ("ribbon", 15, 3),
        ("ribbon", 15, 5),
        ("nested", 15, 3),
        ("nested", 15, 5),
    ):
        boxes = family(m, name)
        pairs = ribbon_pairs(boxes[:-1])
        active = [(i, j) for i, j in pairs if boxes[i] % q == 0]
        t, z = ring(q)
        numerator = (1 - t) ** 2 * prod(1 - t**n for n in boxes[:-1] if n > 0)
        link = diagram(boxes)
        for vals in product(range(q), repeat=len(active)):
            if next((v for v in vals if v), None) != 1:
                continue
            jumps = [0] * len(boxes)
            for (i, j), d in zip(active, vals):
                jumps[i], jumps[j] = d, -d
            denominator = prod(
                (1 - z ** (jumps[i] % q) * t) * (1 - z ** (-jumps[i] % q) * t)
                for i, _ in pairs
            )
            half = normalized(numerator.exquo(denominator))
            x = jump_colors(boxes, jumps, q)
            colors = extend_colors(link, x, q, -1)
            assert (
                half * half
                == closed_polynomial(boxes, x, q)
                == full_polynomial(link, colors, 2, q, -1)
            )
            rows.append(
                dict(
                    order=name,
                    m=m,
                    q=q,
                    pairs=pairs,
                    colors=x,
                    norm_half=coefficients(half),
                )
            )
    return rows


def benchmarks():
    rows = []
    for boxes, printed in [
        ((3, 5, -3, -5, 7), [(223, -44), (1063, -3166)]),
        ((3, 7, 9, 11, 15), [(-8000, 12519), (5713, -8194)]),
    ]:
        link = diagram(boxes)
        for eigen, (a, b) in zip((2, 4), printed):
            (colors,) = color_basis(link, 7, eigen)
            f = full_polynomial(link, colors, 3, 7, eigen)
            t, _ = ring(7)
            assert f == normalized(a * t * t + b * t + a)
            rows.append(
                dict(
                    boxes=boxes,
                    deck=eigen,
                    p=3,
                    q=7,
                    arc_colors=colors,
                    polynomial=coefficients(f),
                    printed_ascending=[a, b, a],
                )
            )
    return rows


def shared():
    rows = []
    for m, q in ((9, 3), (15, 3), (15, 5), (45, 3), (75, 5), (105, 3), (225, 3)):
        boxes = family(m)
        planes = witnesses(boxes, q)
        compared = []
        checked = []
        if m in (15, 45, 75):
            selected = {}
            for witness in planes:
                selected.setdefault(witness["colors"], witness["reason"])
            seen_types = set()
            for x, reason in selected.items():
                f = closed_polynomial(boxes, x, q)
                rec = dict(
                    reason=reason,
                    colors=x,
                    degree=f.degree(),
                    polynomial_sha256=hashlib.sha256(
                        render(coefficients(f))
                    ).hexdigest(),
                )
                if q == 3:
                    rec["odd_circle_pairs"] = rational_circle(f)
                    assert rec["odd_circle_pairs"] > 0
                else:
                    rec["minus_plus_trace_points"] = real_five_witness(f)
                checked.append(rec)
                if m == 15 and reason not in seen_types:
                    link = diagram(boxes)
                    v = extend_colors(link, x, q, -1)
                    assert full_polynomial(link, v, 2, q, -1) == f
                    compared.append(
                        dict(colors=x, reason=reason, polynomial=coefficients(f))
                    )
                    seen_types.add(reason)
        rows.append(
            dict(
                m=m,
                q=q,
                smith=smith(boxes),
                planes=planes,
                full_fox=compared,
                closed_witnesses=checked,
            )
        )
    return rows


def three_fold():
    rows = []
    for m in (7, 11):
        boxes = family(m)
        link = diagram(boxes)
        for a, b in ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3)):
            x = three_colors(boxes, a, b)
            f = full_polynomial(link, extend_colors(link, x, 2, 2), 3, 2, 2)
            count = rational_circle(f)
            assert (count > 0) == bool(a and b)
            row = dict(
                m=m,
                line=[a, b],
                isotropic=isotropic(a, b),
                colors=x,
                odd_circle_pairs=count,
                polynomial=coefficients(f),
            )
            if not (a and b):
                t, _ = ring(2)
                half = ((1 + t**5) * (1 + t**m)).exquo(1 + t)
                assert half * half == f
                row["norm_half"] = coefficients(half)
            rows.append(row)
    forms = {str(r): metabolizers(r) for r in (2, 4)}
    assert [len(forms[k]) for k in ("2", "4")] == [3, 27]
    return dict(polynomials=rows, metabolizer_bases=forms)


def bundle():
    return {
        "hkl.json": benchmarks(),
        "double.json": dict(single=sample_rows(), paired_ribbon=paired_controls()),
        "shared.json": shared(),
        "triple.json": three_fold(),
        "mutants.json": classify(7),
    }


def render(value):
    return (
        json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    ).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "certificates",
    )
    args = parser.parse_args()
    files = {k: render(v) for k, v in bundle().items()}
    files["manifest.json"] = render(
        {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    )
    if args.check:
        if set(path.name for path in args.output.glob("*.json")) != set(files):
            raise ValueError("certificate inventory differs")
        for k, v in files.items():
            if (args.output / k).read_bytes() != v:
                raise ValueError(f"certificate mismatch: {k}")
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        for k, v in files.items():
            (args.output / k).write_bytes(v)
    print(f"{len(files) - 1} certificate files and SHA-256 manifest verified")


if __name__ == "__main__":
    main()
