# How High a Polynomial Degree Is Needed to Beat Linear Estimation?

Self-contained Lean 4 formalization of the exact first improving polynomial degree classification,
exceptional linear-minimax parameter set, quantitative unrestricted gain bound, real cosine
Toeplitz quadrature, moment determinant identity, and explicit degree-seven and resonant-grid
certificates on a three-dimensional Euclidean ball.

## Mathematical Overview

A fair coin reveals either $x$ or $y$ (along with which coordinate was observed) for an unknown
vector $(x, y, z) \in \mathbb{R}^3$ satisfying $x^2 + y^2 + z^2 \le 2$. A decision rule
$Q = (Q_0, Q_1)$ consists of two arbitrary real functions (with no unbiasedness or measurability
assumptions) estimating the weighted total $S_b = x + y + b z$ under worst-case expected squared
error:

$$
\mathcal{L}_b(Q; x, y, z) = \frac{(Q_0(x) - S_b)^2 + (Q_1(y) - S_b)^2}{2}, \qquad \mathcal{R}_b(Q) = \sup_{x^2 + y^2 + z^2 \le 2} \mathcal{L}_b(Q; x, y, z).
$$

1. **Theorem 1 (Classification, `total_classification`):** For $b = 0$ and for $b^2 \ge 2$,
   linear estimation is minimax among all rules, with optimal multipliers $1$ and $2$ and minimax
   risks $1$ and $2 b^2$. For $0 < b^2 < 2$, set $c = b^2 / 2$, $\delta = \arctan c$, and
   $T = \pi / (4 \delta) = h + r$ with $h$ positive and odd and $0 \le r < 2$. The optimal linear
   rule multiplies by $1 + c$ with worst-case risk $(1 + c)^2$. If $r = 0$ or $r = 1 / m$ for a
   positive integer $m$, no rule at all beats linear estimation. Otherwise, setting
   $m = \lceil 1 / r \rceil$, the first improving polynomial degree is $d_{\ast}(b) = 2 m h + 3$:
   through degree $2 m h + 2$ the linear rule is the unique minimizer already on the sphere, and
   at degree $2 m h + 3$ a common polynomial strictly reduces worst-case risk on the entire ball.
2. **Corollary 2 (`every_odd_degree_open_interval`):** Every odd integer $d \ge 5$ arises as the
   first improving degree on a nonempty open interval of positive hidden coefficients
   $(b_1, b_2) \subseteq (0, \sqrt{2})$, and no other finite first improving degree occurs.
3. **Theorem 3 (Size of the gain, `gain_bound`):** Whenever $0 < b^2 < 2$ lies in a
   nonexceptional band with first improving degree $d = 2 m h + 3$, every rule $Q$ incurs loss
   at least $(1 + b^2 / 2)^2 - 4 \pi / (m^4 h^3)$ at some point on the sphere. Thus the gain
   over the best linear rule is at most $4 \pi / (m^4 h^3) \le 32 \pi / (d - 3)^3$.
4. **Lemma 8 (Finite cosine quadrature, `finite_cosine_quadrature`) and Lemma 9 (The moment
   determinant, `moment_determinant`):** A real cosine consequence of the classical
   Carathéodory (1911), Carathéodory-Fejér (1911), and Yang-Xie (2018) trigonometric moment
   representation is proved directly via equal-Gram orthogonal reflections: every positive
   semidefinite real Toeplitz matrix $(c_{\lvert i - j \rvert})_{0 \le i, j \le n}$ admits
   nonnegative weights and angles in $[0, \pi / 2]$ matching its cosine moments, and every
   positive definite Toeplitz matrix admits a positive quadrature charging any prescribed angle
   $t$. Lemma 9 proves the real cleared-denominator Toeplitz moment determinant identity,
   specializing Pastro's (1985) Laurent moments and Vinet-Zhedanov (2001, eqs. (3.16)-(3.20))
   via a real column elimination specializing Krattenthaler (1999, Lemma 3).
5. **Theorem 12 (Appendix A, `ordinary_mean_degree_seven`):** An independent rational certificate
   for estimating the ordinary mean $(x + y + z) / 3$ on $x^2 + y^2 + z^2 \le 2$ shows that the
   minimax linear risk is $1 / 4$, every polynomial rule of degree at most $6$ has risk at least
   $1 / 4$ on the sphere, and a common polynomial of degree $7$ strictly improves on $1 / 4$
   uniformly on the ball.
6. **Appendix B (Lemma 13 and Proposition 14, `resonant_grid_threshold_and_uniqueness`):** At
   the resonant parameter $\delta = \pi / (2 (4 K + 1))$ ($T = 2 K + 1 / 2$, $K \ge 1$), an
   explicit shifted finite-grid quadrature proves that the linear reference rule is the unique
   minimizer through degree $4 K$ already on the sphere, while a common polynomial of degree
   $4 K + 1$ strictly beats it on the whole ball.

## Key Literature Context

- J. Y. Chen, G. Valiant, and P. Valiant, *Worst-case analysis for randomly collected data*,
  NeurIPS 33, 2020 (arXiv:1911.03605, Appendix D, Example 4).
- J. Brown-Cohen, *Faster algorithms and constant lower bounds for the worst-case expected
  error*, NeurIPS 34, 2021 (arXiv:2112.13832, Theorem 2.4).
- J. Tan and V. Syrgkanis, *CausalSmith: a formally grounded, self-improving agentic framework
  for automated research in causal inference*, arXiv:2607.22511, 2026.
- CausalSmith, [*Off-policy Fourier overlap*](https://huggingface.co/datasets/jytan12/causalsmith-runs/blob/e81c31bc0573e25405e95d711b481c8e54b87783/downgraded/exp_offpolicy_fourier_overlap_minimax_frontier_v1.tar.zst), archived run, 2026.
- P. I. Pastro, *Orthogonal polynomials and some q-beta integrals of Ramanujan*, J. Math. Anal.
  Appl. 112:517-540, 1985; L. Vinet and A. Zhedanov, *Spectral transformations of the Laurent
  biorthogonal polynomials, II. Pastro polynomials*, Canad. Math. Bull. 44:337-345, 2001 (eqs.
  (3.16)-(3.20)); A. Zhedanov, SIGMA 16, 140, 2020; C. Krattenthaler, *Advanced determinant
  calculus*, Sém. Lothar. Combin. 42, Article B42q, 1999 (arXiv:math/9902004, Lemma 3).
- C. Carathéodory, Rend. Circ. Mat. Palermo 32:193-217, 1911; C. Carathéodory and L. Fejér,
  Rend. Circ. Mat. Palermo 32:218-239, 1911; Z. Yang and L. Xie, *Frequency-selective Vandermonde
  decomposition of Toeplitz matrices with applications*, Signal Processing 142:157-167, 2018
  (arXiv:1605.02431, Theorem 1); L. Gurvits and H. Barnum, Phys. Rev. A 66, 062311, 2002;
  H.-H. Chao and L. Vandenberghe, arXiv:1604.02500, 2016; F. Peherstorfer, *Positive
  trigonometric quadrature formulas and quadrature on the unit circle*, Math. Comp.
  80:1685-1701, 2011 (arXiv:1001.2451, Theorem 3.1).
- D. Bertsimas, D. A. Iancu, and P. A. Parrilo, *A hierarchy of near-optimal policies for
  multistage adaptive optimization*, IEEE Trans. Automat. Control 56:2809-2824, 2011; T. Schramm
  and A. S. Wein, *Computational barriers to estimation from low-degree polynomials*, Ann.
  Statist. 50:1833-1858, 2022.
- A. Gattami and B. Bernhardsson, *Minimax team decision problems*, Proc. ACC, pp. 766-771,
  2007; A. Gattami, arXiv:1209.2551, 2012, and arXiv:1506.00777v1, 2015 (IEEE TCNS 4:555-563,
  2017).
- O. P. Aggarwal, Ann. Math. Statist. 30:206-218, 1959; E. L. Lehmann and G. Casella, *Theory
  of Point Estimation*, 2nd ed., Springer, 1998; M. S. Pinsker, Probl. Inf. Transm. 16:120-133,
  1980; I. A. Ibragimov and R. Z. Has'minskii, Theory Probab. Appl. 29:18-32, 1984; D. L.
  Donoho, R. C. Liu, and B. MacGibbon, Ann. Statist. 18:1416-1437, 1990.

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib with no external third-party Lean
dependencies:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all seven principal
  theorems in elementary real analysis and linear algebra.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.
- A prior independent Lean 4 formalization by Jon McBee (*Sharp rank thresholds for multilevel
  Toeplitz matrices*, Hexagon `2612.01729v1`, 2026,
  [Pencils.lean](https://github.com/coracle-us/conjectures/blob/1ac141636871edff8a269c7dd843e98edfebe404/preprints/toeplitz-rank-thresholds/proofs/lean/Pencils.lean))
  proves a more general complex Vandermonde decomposition; our formalization is independent and
  proves the real cosine quadrature directly via orthogonal reflections on Mathlib alone.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
