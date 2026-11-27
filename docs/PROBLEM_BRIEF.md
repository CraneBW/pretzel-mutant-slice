# Problem Brief: Problem ⑤ — Non-Sliceness of Infinite Mutant Pretzel Knot Families

**Workspace**: `/home/ran/问题/pretzel-mutant-slice`
**Date**: 2026-11-27
**Novelty Status**: Confirmed open as of 2026-11-27 across arXiv `math.GT` and published literature.

---

## 1. Literature Audit & Exact Context

1. **Core motivating paper**: Ana G. Lecuona & Andy Wand, *"Fibered ribbon pretzels"*, *Bull. London Math. Soc.* Vol. 58, Issue 1, e70271 (2026), [`arXiv:2408.03644v2`](https://arxiv.org/abs/2408.03644) (`references/2408.03644v2_src/main.tex`).
   - Theorem 1.1 classifies prime non-exceptional fibered ribbon pretzel knots **up to mutation** (parameter reordering).
   - Lines 97–98 highlight the 7-strand Type 2B family with parameters $\{3,-3,5,-5,7,-7,4\}$:
     - $K_7^{\mathrm{rib}} = P(3,-3,5,-5,7,-7,4)$: **fibered and ribbon**;
     - $K'_7 = P(3,5,7,-7,-5,-3,4)$: **ribbon, not fibered**;
     - $K_7 = P(3,-5,7,-3,5,-7,4)$: **fibered**, and Dunfield checked (private comm., SnapPy HKL implementation) that this single knot is not slice (hence not ribbon);
     - $K'''_7 = P(3,5,7,-3,-5,-7,4)$: **neither fibered nor ribbon**.
   - Line 177 explicitly remarks that twisted Alexander polynomials "involve intricate computations which do not play well with infinite families", citing Allison N. Miller's 4-strand Type 3 theorem as the sole infinite-family precedent.
2. **Related & foundational references (local sources in `references/`, gitignored)**:
   - **Herald–Kirk–Livingston**, *"Metabelian representations, twisted Alexander polynomials, knot slicing, and mutation"*, *Math. Z.* 265 (2010), 925–949, [`arXiv:0804.1355v1`](https://arxiv.org/abs/0804.1355) (`references/0804.1355v1_src/twisted_arxiv.tex`): Theorem 4.1 (Shapiro reduction to $\mathrm{GL}_p(\mathbb{Q}[\zeta_q][t^{\pm 1}])$), Theorem 5.1 (topological slicing norm obstruction for **any distinct primes $p, q$ with $q \neq 2$**, explicitly including $p = 2$ — see Remark p. 11 and Section 6 examples $12_{n221}, 12_{n681}, 12_{n812}$), Lemma 5.2 (proper metabolizer reduction mod $q$), Lemma 5.5 (modular Gauss lemma).
   - **Allison N. Miller**, *"Distinguishing mutant pretzel knots in concordance"*, *JKTR* 26 (2017), [`arXiv:1502.05077v1`](https://arxiv.org/abs/1502.05077) (`references/1502.05077v1_src/twistedalex.tex`): infinite 4-strand Type 3 family $P(2n, m, -(2n\pm 1), -m)$ via $p$-fold covers ($q = 2$, Livingston's Theorem 2.3).
   - **Aceto–Kim–Park–Ray**, *"Pretzel links, mutation, and the slice-ribbon conjecture"*, *MRL* 28 (2021), [`arXiv:1805.02885v2`](https://arxiv.org/abs/1805.02885) (`references/1805.02885v2_src/`).
   - **Suman Saurabh**, *"Exceptional pretzel knots are not algebraically slice"*, [`arXiv:2609.34522`](https://arxiv.org/abs/2609.34522) (Sept 2026): resolves Lecuona's 3-strand exceptional family $P(a, -a-2, -(a+1)^2/2)$ via Fox–Milnor; orthogonal to mutant Type 2B pretzel families.

---

## 2. Exact Mathematical Problem & Goals

Consider the 7-strand Type 2B fibered pretzel knot family
$$K_m = P(3, -5, m, -3, 5, -m, 4) \qquad (m \ge 3\text{ odd}),$$
alongside its fibered ribbon mutant $K_m^{\mathrm{rib}} = P(3, -3, 5, -5, m, -m, 4)$ and its non-fibered mutant $K'''_m = P(3, 5, m, -3, -5, -m, 4)$.

- Note that $K_3 = P(3,-5,3,-3,5,-3,4)$ and $K_5 = P(3,-5,5,-3,5,-5,4)$ are **ribbon** (adjacent opposite pairs cancel sequentially down to the unknot $P(4)$), providing an exact built-in sanity check: every valid slicing obstruction must vanish on $K_3, K_5$, and $K_m^{\mathrm{rib}}$.
- For every odd $m \ge 3$, $K_m$ and $K_m^{\mathrm{rib}}$ are positive mutants with **identical double branched cover** $\Sigma_2(K_m)$ (a Seifert fibered space with Euler number $-1/4$ and determinant $(15m)^2$) and identical untwisted Alexander polynomial
  $$\Delta_{K_m}(t) = \left(\frac{t^3+1}{t+1}\right)^2 \left(\frac{t^5+1}{t+1}\right)^2 \left(\frac{t^m+1}{t+1}\right)^2.$$
  Thus all double-branched-cover 3-manifold obstructions (Donaldson diagonalization, $d$-invariants, Casson–Gordon obstructions depending only on $\Sigma_2$, Alexander/Fox–Milnor, signature, $s$, $\tau$) vanish identically on $K_m$.

### Primary & Stretch Research Objectives
1. **Primary Goal**: Prove rigorously that for an explicit infinite arithmetic progression of odd $m \ge 7$ — and ideally **ALL odd $m \ge 7$** (investigate $3 \nmid m$, $5 \nmid m$, and the remaining $15 \mid m$ case!) — the fibered mutant pretzel knot $K_m = P(3,-5,m,-3,5,-m,4)$ is **not topologically slice** (hence neither smoothly slice nor ribbon).
2. **Conceptual & Structural Generalizations (Strongly Encouraged!)**:
   - Derive **exact closed-form formulas** for the reduced twisted Alexander polynomials $\widetilde{\Delta}_{X_p(K_m), \chi}(t)$ as explicit functions of $(m, t)$ (and more generally for multi-parameter Type 2B mutant pretzel families $P(a, -b, m, -a, b, -m, 2c)$ or arbitrary cyclic orderings of $\{a,-a,b,-b,m,-m,2c\}$!).
   - Explain cleanly **how the twisted Alexander invariant reads the mutation order** (e.g., why interleaving $+a, -a$ with non-cancelling blocks breaks the norm factorization while adjacent opposite pairs preserve it, and handle $K'''_m = P(3,5,m,-3,-5,-m,4)$ and other non-detectably-ribbon mutants of $\{3,-3,5,-5,m,-m,4\}$!).
   - Investigate **all** remaining residue classes ($15 \mid m$, including prime factors $\ell \ge 7$ of $m$ AND pure $3^a 5^b$ powers like $m = 15, 45, 75, \dots$ via linking-form metabolizer analysis if feasible!).

---

## 3. Stage 0 Preliminary Breakthrough Findings

Preliminary exact Wirtinger/Fox computations in Stage 0 revealed two extraordinary algebraic handles:

1. **Handle A (2-fold cover $p = 2$, odd prime $q \in \{3, 5\}$ — 1-dimensional irreducible homology, ZERO metabolizer branching!)**:
   - Because of the even parameter $4$, the Seifert homology $H_1(\Sigma_2(K_m))$ has **cyclic** $q$-primary parts:
     - $H_1(\Sigma_2(K_m))_{(3)} \cong \mathbb{Z}_9$ whenever $3 \nmid m$ $\implies$ $H_1(\Sigma_2(K_m); \mathbb{F}_3) \cong \mathbb{F}_3$ (1-dimensional!).
     - $H_1(\Sigma_2(K_m))_{(5)} \cong \mathbb{Z}_{25}$ whenever $5 \nmid m$ $\implies$ $H_1(\Sigma_2(K_m); \mathbb{F}_5) \cong \mathbb{F}_5$ (1-dimensional!).
     - More generally, for any odd prime $\ell \mid m$ with $\ell \notin \{3, 5\}$, $H_1(\Sigma_2(K_m))_{(\ell)} \cong \mathbb{Z}_{\ell^{2 v_\ell(m)}}$ is cyclic $\implies$ 1-dimensional mod $\ell$!
   - By Herald–Kirk–Livingston Theorem 5.1 & Lemma 5.2 (valid for $p = 2$ and any odd prime $q$, carefully re-verify all hypotheses in Kirk–Livingston 1999 & HKL 2010!), the image of any invariant metabolizer in $H_1(\Sigma_2(K_m); \mathbb{F}_q)$ is $0$.
   - Crucially, the unique (up to scalar) mod-$3$ (resp. mod-$5$) Fox coloring on $K_m$ is **constant** on both the $+m$ and $-m$ twist boxes (e.g., top-arc colors `[0,1,1,1,0,0,0]` for $q=3$ and `[0,0,c,c,c,0,0]` for $q=5$), and every $2\times 2$ arc matrix satisfies $M^2 = t I$! Thus the 7-twist-box (14-generator) presentation collapses to a tiny explicit formula in $(m, t)$!
   - Stage 0 smoke tests confirmed:
     - $p=2, q=3$: $K_5$ (ribbon) gives $(t-1)^2 \Phi_5(t)^4$ (norm), $K_7^{\mathrm{rib}}$ gives $(t-1)^2 \Phi_5(t)^2 \Phi_7(t)^2$ (norm), while $K_7$ and $K'''_7$ fail norm factorization mod $103$.
     - $p=2, q=5$: $K_3$ and $K_7^{\mathrm{rib}}$ give norms, while $K_7, K'''_7, K_9, K_{11}$ fail norm factorization mod $101$ (e.g., $K_{11}$ has a degree-18 irreducible factor mod $101$ inside a degree-30 polynomial).

2. **Handle B (3-fold cover $p = 3, q = 2$ — independent cross-check & real $\mathbb{C}[t^{\pm 1}]$ obstruction)**:
   - Whenever $3 \nmid m$, $H_1(\Sigma_3(K_m)) \cong \mathbb{F}_4 \oplus \mathbb{F}_4$ has 5 $\mathbb{F}_4$-lines; the 2 single-box lines give norms while all 3 simultaneous $(+3,-3)$ lines give explicit non-norms in $\mathbb{C}[t^{\pm 1}]$ (e.g., $\Phi_{10}(t)$ with odd multiplicity $1$, or sign change of $F(e^{i\theta})$ on $S^1$).

---

## 4. Verification, Hygiene, & Formalization Requirements

- **Environment & Memory**: Use system Python (`python3` with `sympy`, `numpy`, `scipy`, `gmpy2`) or local `.venv`; enforce `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1` and peak RAM `< 4 GiB`. Lean 4.36.0 is at `/home/ran/问题/.elan/toolchains/leanprover--lean4---v4.36.0/bin`.
- **Independent Self-Verification**:
  - Cross-check any reduced twist-box Fox formula directly against the full unreduced Wirtinger presentation on small $m$ (including $m=3,5,7,9,11,13$).
  - Cross-check our twisted Alexander engine against HKL's published benchmarks (`P(3,5,-3,-5,7)` at $p=3, q=7$ giving $223t^2-44t+223$ and $1063t^2-3166t+1063$, plus `P(3,7,9,11,15)` and/or `12_{n221}` at $p=2, q=3$).
  - Verify ribbon controls ($K_3, K_5, K_m^{\mathrm{rib}}$, $K'_m$) produce norms.
  - All JSON certificates sealed by `certificates/manifest.json` (SHA-256), tests in `tests/` passing deterministically without touching `references/` or hardcoding `/home/ran/...`, and `ruff check src tests` passing cleanly.
- **Pure Lean 4.36.0 Formalization** (`lean/`): Standalone (no Mathlib), zero warnings, zero `sorry`/`admit`/`axiom`/`Classical.choice`/`Lean.ofReduceBool`, formalizing the core algebraic pillars of the infinite-family proof (e.g., cyclic $q$-primary Seifert homology criterion, $2\times 2$ matrix-power/twist-box Fox reduction identities, norm-obstruction theorems such as modular Gauss/degree-partition or unit-circle sign/multiplicity criteria, and exact polynomial identities for the infinite families).
- **Proof Documentation**: Complete Chinese proof notes in `docs/PROOF_NOTES.md` covering every theorem, proof, general mechanism, edge case, and certificate.
