import hashlib
import json
from collections import Counter
from pathlib import Path

import pytest

from pretzel.certify import bundle, render
from pretzel.family import (
    classify,
    crossings,
    family,
    ribbon_word,
    single_colors,
    smith,
)
from pretzel.formula import closed_polynomial, single_polynomial
from pretzel.fox import full_polynomial
from pretzel.obstruction import witnesses
from pretzel.triple import isotropic, linking
from pretzel.wirtinger import diagram, extend_colors

CERT = Path(__file__).resolve().parents[1] / "certificates"


def test_recompute_all_certificates():
    manifest = json.loads((CERT / "manifest.json").read_text())
    expected = bundle()
    assert (
        set(expected)
        == set(manifest)
        == {p.name for p in CERT.glob("*.json")} - {"manifest.json"}
    )
    for name, value in expected.items():
        data = (CERT / name).read_bytes()
        assert render(value) == data
        assert hashlib.sha256(data).hexdigest() == manifest[name]


@pytest.mark.parametrize(
    "m,factors",
    [(7, [11025]), (15, [15, 15, 225]), (45, [15, 15, 2025]), (75, [15, 15, 5625])],
)
def test_smith(m, factors):
    assert smith(family(m)) == factors


@pytest.mark.parametrize("m,q", [(9, 3), (25, 5), (15, 3)])
def test_every_interlaced_order_and_plane(m, q):
    for row in classify(m):
        if not row["ribbon"]:
            choices = witnesses((*row["word"], 4), q)
            assert len({w["plane"] for w in choices}) == q * q + q + 1
    cells = Counter((r["fibered"], r["ribbon"]) for r in classify(m))
    assert cells == {
        (False, False): 234,
        (False, True): 90,
        (True, True): 30,
        (True, False): 6,
    }


@pytest.mark.parametrize("m", [3, 5])
def test_ribbon_reductions(m):
    assert ribbon_word(family(m)[:-1])


@pytest.mark.parametrize(
    "boxes,active,q",
    [
        ((7, -9, 11, -7, 9, -11, -6), 7, 7),
        ((3, -5, 7, -3, 5, -7, 4), 7, 7),
    ],
)
def test_different_prime_and_even_box(boxes, active, q):
    top = single_colors(boxes, active, q)
    link = diagram(boxes)
    colors = extend_colors(link, top, q, -1)
    assert crossings(boxes)
    assert (
        full_polynomial(link, colors, 2, q, -1)
        == closed_polynomial(boxes, top, q)
        == single_polynomial(boxes, active, q)
    )


def test_three_fold_linking():
    lines = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]
    assert [isotropic(*v) for v in lines] == [True, True, True, False, False]
    vectors = [(a, b) for a in range(4) for b in range(4)]
    for x in vectors[1:]:
        assert linking(x, x) == 0
        assert any(linking(x, y) for y in vectors)


def test_incompatible_character_rejected():
    with pytest.raises(ValueError):
        closed_polynomial(family(7), [0, 1, 2, 1, 0, 0, 0], 3)
