# Complete Slice–Ribbon Classification of the 7-Strand Mutant Pretzel Family $P(\{3,-3,5,-5,m,-m\}, 4)$

This repository resolves the topological slice, smooth slice, and ribbon status of **all 360** unoriented isotopy classes of 7-strand Type 2B mutant pretzel knots with parameters $\{3,-3,5,-5,m,-m,4\}$ for **every odd integer $m \ge 7$**—including every shared-prime case $15 \mid m$ ($m = 15, 45, 75, \dots$)—using **only 2-fold branched cover** metabelian twisted Alexander polynomials (Herald–Kirk–Livingston obstructions) together with closed-form $2\times 2$ Schur-complement determinants, exact unit-circle sign-change criteria, a shared-prime linking-form metabolizer rank bound, deterministic characteristic-zero certificates, and a standalone pure **Lean 4.36.0** formalization.

## Main Theorem

**Theorem A.** Fix any odd integer $m \ge 7$. Arrange $\{3, -3, 5, -5, m, -m\}$ in any order $(n_0, \dots, n_5)$ and append the even parameter $4$ to form the 7-strand pretzel knot $K = P(n_0, \dots, n_5, 4)$. Connect each opposite-sign pair $\{+A, -A\}$ ($A \in \{3, 5, m\}$) by a chord among the six positions $\{0, \dots, 5\}$. Then:

1. $K$ is **topologically slice** if and only if the three chords are **pairwise non-crossing**, in which case $K$ is explicitly **ribbon** (via sequential adjacent opposite-pair band moves down to the unknot $P(4)$).
2. Whenever any two chords **cross**, $K$ is **not topologically slice** (and hence neither smoothly slice nor ribbon).

In particular, for **every odd $m \ge 7$** (including all $3 \mid m$, $5 \mid m$, and $15 \mid m$):
- the fibered mutant family $K_m = P(3, -5, m, -3, 5, -m, 4)$ highlighted by Lecuona–Wand (`arXiv:2408.03644`, where only $m = 7$ was checked via SnapPy) is **not topologically slice**;
- the non-fibered companion family $K'''_m = P(3, 5, m, -3, -5, -m, 4)$ is **not topologically slice**;
- the ribbon controls $K_3, K_5$, the fibered ribbon family $K_m^{\mathrm{rib}} = P(3,-3,5,-5,m,-m,4)$, and the nested non-fibered ribbon family $K'_m = P(3,5,m,-m,-5,-3,4)$ all yield exact norm factorizations.

Across all $6!/2 = 360$ unoriented Montesinos isotopy classes for each odd $m \ge 7$:

| 360 unoriented classes (every odd $m \ge 7$) | Fibered | Non-fibered | Total |
|---|---:|---:|---:|
| Non-crossing chords (explicitly **ribbon**) | 30 | 90 | 120 |
| Crossing chords (**not topologically slice**) | 6 | 234 | 240 |

The same closed-form obstruction extends directly to general 7-strand Type 2B families $P(\{a,-a,b,-b,M,-M\}, 2c)$ ($a,b,M \ge 3$ distinct odd, $c \neq 0$) whenever either some crossed chord has a dedicated odd prime $q \nmid 2c$ or the largest length $M$ shares an odd prime $q \nmid 2c$ with exactly one other length $B$ satisfying $v_q(B) = 1$ and $M > q$.

## Proof Highlights

1. **Exact $2 \times 2$ Closed Formulas (Sections 3–4)**:
   Eliminating the internal twist-box arcs of the 7-strand Wirtinger presentation yields a $2 \times 2$ Schur-complement identity $\widetilde{\Delta} \doteq \frac{\prod_{i=0}^6 \det J_i}{(1-t)^8} \det\!\left(\sum_{i=0}^6 J_i^{-1}\right)$ over $\mathbb{Q}(\zeta_q)[t]$. For any single-pair character supported on $\pm A$ ($q \mid A$), it simplifies to
   $$\widetilde{\Delta}(t) \doteq G(t)^2 \Bigl(1 + c h_0 (1+t) R(t) + c^2 h_0 (1-t)^2 R(t)^2\Bigr),$$
   where $h_0 = 2 - \zeta_q - \zeta_q^{-1}$ and $R(t) = \sum \operatorname{sgn}(n_i) R_{|n_i|}(t)$ sums **exclusively over the odd boxes lying strictly between $+A$ and $-A$**, making the dependence on mutation order completely transparent.
2. **Exact Unit-Circle Sign-Change Obstructions (Section 5)**:
   On the unit circle $t = e^{2i\theta}$, any norm divided by a real reciprocal norm cannot change sign. Both the single-pair formula (positive at $\theta = \pi/2$, negative near $\theta = \pi/j$ for the largest crossing length $j$) and the multi-pair formula (positive at $\theta = \pi/2$, negative near $\theta = \pi/M$ whenever the midpoints $h_+ \neq h_-$ of $\pm M$ differ and the number of nonzero jumps is even) produce strict sign changes on $S^1$, ruling out norm factorization even over $\mathbb{C}[t^{\pm 1}]$.
3. **Shared-Prime Linking Form & Projective Plane Covering (Section 6)**:
   When $q \in \{3, 5\}$ divides both $B = q$ and $M = m$ (covering all $3 \mid m$ and $5 \mid m$, hence all $15 \mid m$!), the star plumbing matrix proves $H_1(\Sigma_2(K))_{(q)} \cong \mathbb{Z}/q \oplus \mathbb{Z}/q \oplus \mathbb{Z}/q^{2e}$, and self-linking denominator obstruction forces every metabolizer $A_q$ to be non-cyclic, so its annihilator $W \subset V \cong \mathbb{F}_q^3$ has $\dim_{\mathbb{F}_q} W \ge 2$. Every projective line $\mathbb{P}(W) \subset \mathbb{P}^2(\mathbb{F}_q)$ hits either a crossed single-pair character (when $W = H = \{h_+ = h_-\}$) or an even-support character outside $H$ (for all $q \ge 3$).
4. **3-Fold Branched Cover Surgery Analysis (Section 8)**:
   We also compute the exact linking form of $\Sigma_3(K_m)$ by tracking the $\pm 1/2$ surgery on the three lifts of the $+4$-box crossing circle: $B(a,b') + B(b,a')$ on $\mathbb{F}_4^2$, showing why the two single-box axes remain unobstructed metabolizers in $\Sigma_3$ (yielding norms $(t+1)^2\Phi_{10}^2\Phi_{2m}^2$) while $\Sigma_2$ closes every metabolizer.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Complete arXiv-ready LaTeX manuscript and compiled 0-warning PDF.
- `docs/PROOF_NOTES.md`: Complete Chinese mathematical proof notes and certificate audit; `docs/PROBLEM_BRIEF.md`: Stage 0 specification.
- `src/pretzel/`: Exact characteristic-zero Python package (`family.py`, `formula.py`, `wirtinger.py`, `fox.py`, `obstruction.py`, `triple.py`, `certify.py`). Uses certified Lucas–Lehmer Mersenne primes for exact full-diagram Fox cofactor lifting and exact Sturm / $\mathbb{Q}(\sqrt{5})$ sign arithmetic—zero floating-point approximations.
- `certificates/`: Five deterministic JSON certificates (`hkl.json`, `double.json`, `shared.json`, `triple.json`, `mutants.json`) sealed by SHA-256 in `certificates/manifest.json`. Includes full reproduction of Herald–Kirk–Livingston's published 5-strand benchmarks $P(3,5,-3,-5,7)$ and $P(3,7,9,11,15)$.
- `tests/test_proof.py`: 14 deterministic `pytest` tests verifying full certificate recomputation, Smith normal forms, all 240 interlaced orderings $\times$ all projective planes, ribbon controls, general primes/even twists, and 3-fold linking.
- `lean/`: Standalone pure **Lean 4.36.0** formalization (`PretzelCore.lean`, `Audit.lean`, zero external dependencies) checking 59 theorem declarations in `namespace Pretzel` with `-DwarningAsError=true`, zero `sorry`/`admit`/`axiom`/`Classical.choice`/`Lean.ofReduceBool`.

## Quick Verification

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1

# 1. Run full pytest verification suite (14 tests, ~27s, < 70 MiB RSS)
python -m pytest -v

# 2. Independently recompute and byte-verify all 5 JSON certificates & SHA-256 manifest
PYTHONPATH=src python -m pretzel.certify --check

# 3. Verify lint hygiene
ruff check src tests

# 4. Clean pure Lean 4.36.0 build and axiom audit (requires Lean 4.36.0 on PATH)
cd lean && lake clean && lake build && lake env lean -DwarningAsError=true Audit.lean
```

## Key References

- A. G. Lecuona & A. Wand, *Fibered ribbon pretzels*, Bull. London Math. Soc. **58** (2026), e70271, [arXiv:2408.03644](https://arxiv.org/abs/2408.03644).
- C. Herald, P. Kirk & C. Livingston, *Metabelian representations, twisted Alexander polynomials, knot slicing, and mutation*, Math. Z. **265** (2010), 925–949, [arXiv:0804.1355](https://arxiv.org/abs/0804.1355).
- P. Kirk & C. Livingston, *Twisted Alexander invariants, Reidemeister torsion, and Casson–Gordon invariants*, Topology **38** (1999), 635–661.
- A. N. Miller, *Distinguishing mutant pretzel knots in concordance*, J. Knot Theory Ramifications **26** (2017), [arXiv:1502.05077](https://arxiv.org/abs/1502.05077).
- A. G. Lecuona, *On the slice-ribbon conjecture for pretzel knots*, Algebr. Geom. Topol. **15** (2015), 2133–2173, [arXiv:1309.0550](https://arxiv.org/abs/1309.0550).
- D. Gabai, *Genera of the alternating links*, Duke Math. J. **53** (1986), 677–681; *Detecting fibred links in $S^3$*, Comment. Math. Helv. **61** (1986), 519–555.
- F. Bonahon & L. Siebenmann, *Geometric splittings of knots, and Conway's algebraic knots*, Chapter 11.

## License

MIT License — see [LICENSE](LICENSE).
