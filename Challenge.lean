module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # How High a Polynomial Degree Is Needed to Beat Linear Estimation?

A fair coin reveals either `x 0` or `x 1` (along with which coordinate was revealed) for an
unknown vector `x : Fin 3 → ℝ` in the closed ball `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2`. The goal
is to estimate the weighted total `x 0 + x 1 + b * x 2` (or the ordinary mean
`(x 0 + x 1 + x 2) / 3`) under worst-case expected squared error, using a pair of arbitrary
functions `Q : Bool → ℝ → ℝ` without unbiasedness or measurability assumptions.

These seven theorems establish:
1. Complete classification for all real `b` (`b = 0`, `b² ≥ 2`, and `0 < b² < 2`), distinguishing
   the exceptional parameters where linear estimation is minimax among all rules from the open
   bands where the first improving polynomial degree is `2 m h + 3` with unique linear minimizer
   through degree `2 m h + 2` on the sphere (Theorem 1).
2. Realization of every odd degree `≥ 5` on a nonempty open interval of positive hidden
   coefficients, and impossibility of any other finite first improving degree (Corollary 2).
3. Quantitative upper bound `4 π / (m⁴ h³) ≤ 32 π / (d - 3)³` on the unrestricted risk gain
   available to arbitrary rules (Theorem 3).
4. Finite real cosine quadrature from positive semidefinite and positive definite real Toeplitz
   matrices, including charging any prescribed angle (Lemma 8).
5. The real cleared-denominator Toeplitz moment determinant identity specializing Pastro's
   Laurent moments and Vinet-Zhedanov (Lemma 9).
6. Independent rational certificate for the ordinary mean on the ball: linear minimax risk `1/4`,
   no polynomial improvement through degree `6`, and strict improvement by a common degree-`7`
   polynomial (Theorem 12, Appendix A).
7. Independent resonant finite-grid certificate at `δ = π / (2 (4 K + 1))` (`T = 2 K + 1/2`),
   giving first improving degree `4 K + 1` and sphere uniqueness through degree `4 K`
   (Appendix B, Lemma 13 and Proposition 14). -/

@[expose] public section

noncomputable section

namespace PolynomialDegree.Main

open Finset Matrix Real

/-! ## Sampling experiment, polynomial rules, and parameter regimes -/

/-- A decision rule specifies separate real responses for observing `x 0` (`false`) or `x 1` (`true`). -/
abbrev Rule := Bool → ℝ → ℝ

/-- Common scalar linear rule `t ↦ a * t` on both draws. -/
def linearRule (a : ℝ) : Rule := fun _ t => a * t

/-- Closed Euclidean ball `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2`. -/
def inBall (x : Fin 3 → ℝ) : Prop := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2

/-- Bounding sphere `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2`. -/
def onSphere (x : Fin 3 → ℝ) : Prop := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2

/-- Expected squared error over the fair coin for estimating the weighted total `x 0 + x 1 + b * x 2`. -/
def totalRisk (b : ℝ) (Q : Rule) (x : Fin 3 → ℝ) : ℝ :=
  ((Q false (x 0) - (x 0 + x 1 + b * x 2)) ^ 2 +
   (Q true (x 1) - (x 0 + x 1 + b * x 2)) ^ 2) / 2

/-- Expected squared error over the fair coin for estimating the ordinary mean `(x 0 + x 1 + x 2) / 3`. -/
def meanRisk (Q : Rule) (x : Fin 3 → ℝ) : ℝ :=
  ((Q false (x 0) - (x 0 + x 1 + x 2) / 3) ^ 2 +
   (Q true (x 1) - (x 0 + x 1 + x 2) / 3) ^ 2) / 2

/-- A rule whose response on each draw is a real polynomial of degree at most `k`. -/
def polyRule (Q : Rule) (k : ℕ) : Prop :=
  ∀ i : Bool, ∃ a : Fin (k + 1) → ℝ, ∀ t : ℝ, Q i t = ∑ j, a j * t ^ (j : ℕ)

/-- Linear rule `t ↦ a * t` has worst-case risk `E` on the ball and is minimax among all rules
(already witnessed on the sphere). -/
def OptimalLine (b a E : ℝ) : Prop :=
  (∀ x, inBall x → totalRisk b (linearRule a) x ≤ E) ∧
  ∀ Q : Rule, ∃ x, onSphere x ∧ E ≤ totalRisk b Q x

/-- Linear rule `t ↦ a * t` is the unique minimax polynomial rule through degree `d` even on the
sphere, while a common polynomial of degree at most `d + 1` strictly beats `E` on the whole ball. -/
def TotalThreshold (b a E : ℝ) (d : ℕ) : Prop :=
  polyRule (linearRule a) d ∧
  (∀ x, inBall x → totalRisk b (linearRule a) x ≤ E) ∧
  (∀ Q : Rule, polyRule Q d → ∃ x, onSphere x ∧ E ≤ totalRisk b Q x) ∧
  (∀ Q : Rule, polyRule Q d → Q ≠ linearRule a → ∃ x, onSphere x ∧ E < totalRisk b Q x) ∧
  ∃ (Q : Rule) (e : ℝ), polyRule Q (d + 1) ∧
    (∀ t, Q false t = Q true t) ∧ e < E ∧ ∀ x, inBall x → totalRisk b Q x ≤ e

/-- Exceptional angles `T = π / (4 δ)` equal to an odd integer `h` or `h + 1 / m`. -/
def Exceptional (δ : ℝ) : Prop :=
  (∃ h : ℕ, Odd h ∧ δ = π / (4 * (h : ℝ))) ∨
    ∃ h m : ℕ, Odd h ∧ 0 < m ∧ π / (4 * δ) = h + 1 / (m : ℝ)

/-- Open parameter band `T = π / (4 δ) = h + r` with odd `h`, `0 < r < 2`, and `m = ⌈1 / r⌉`
strictly above `1 / r`. -/
def Band (δ : ℝ) (h m : ℕ) (r : ℝ) : Prop :=
  Odd h ∧ r ∈ Set.Ioo 0 2 ∧ π / (4 * δ) = h + r ∧ 0 < m ∧
    ((m : ℝ) - 1) * r < 1 ∧ 1 < (m : ℝ) * r

/-! ## Real Toeplitz matrices and moment determinants -/

/-- Symmetric real Toeplitz matrix `(c |i - j|)_{0 ≤ i, j ≤ n}`. -/
def toeplitz (c : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => c (Nat.dist i.val j.val)

/-- Phase angle `α_j = 2 j (π/4 - δ) - δ`. -/
def turn (δ : ℝ) (j : ℕ) : ℝ := (j : ℝ) * (2 * (π / 4 - δ)) - δ

/-- Determinant pivot `σ_j = sin (2 (j + 1) (π/4 - δ)) * cos (2 j (π/4 - δ))`. -/
def pivot (δ : ℝ) (j : ℕ) : ℝ :=
  sin (2 * ((j : ℝ) + 1) * (π / 4 - δ)) * cos (2 * (j : ℝ) * (π / 4 - δ))

/-- Moment sequence `C_0 = 1`, `C_{j + 1} = tan (α_j) C_j`. -/
def moment (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => tan (turn δ j) * moment δ j

/-- Product of cosine denominators `∏_{j < n} cos α_j`. -/
def denomFactor (δ : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, cos (turn δ j)

/-- Triangular product `∏_{i < n} ∏_{j ≤ i} f j = ∏_{k < n} (f k)^{n - k}`. -/
def triangle (f : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, ∏ j ∈ range (i + 1), f j

/-! ## Principal theorems -/

/-- Complete classification for all real hidden coefficients `b` (Theorem 1): linear estimation is
minimax among all rules for `b = 0` (`a = 1`, risk `1`), `b² ≥ 2` (`a = 2`, risk `2 b²`), and
precisely at `Exceptional (arctan (b² / 2))` when `0 < b² < 2`; on every nonexceptional band
`Band (arctan (b² / 2)) h m r`, the first improving degree is `2 m h + 3` with unique linear
minimizer through degree `2 m h + 2` even on the sphere. -/
theorem total_classification :
    ∀ b : ℝ,
      (b = 0 → OptimalLine b 1 1) ∧
      (2 ≤ b ^ 2 → OptimalLine b 2 (2 * b ^ 2)) ∧
      (0 < b ^ 2 → b ^ 2 < 2 →
        let δ := arctan (b ^ 2 / 2)
        let a := 1 + b ^ 2 / 2
        (OptimalLine b a (a ^ 2) ↔ Exceptional δ) ∧
        (¬ Exceptional δ ↔ ∃ h m r, Band δ h m r) ∧
        ∀ h m r, Band δ h m r → TotalThreshold b a (a ^ 2) (2 * m * h + 2)) := by
  sorry

/-- Every odd degree from five onward occurs on a nonempty open interval of positive coefficients,
and no other finite first improving degree occurs (Corollary 2). -/
theorem every_odd_degree_open_interval :
    (∀ m : ℕ, 0 < m → ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < b₂ ∧ b₂ ^ 2 < 2 ∧
      ∀ b ∈ Set.Ioo b₁ b₂, TotalThreshold b (1 + b ^ 2 / 2) ((1 + b ^ 2 / 2) ^ 2) (2 * m + 2)) ∧
    (∀ (h m : ℕ) (r : ℝ) (δ : ℝ), Band δ h m r → Odd (2 * m * h + 3) ∧ 5 ≤ 2 * m * h + 3) := by
  sorry

/-- Quantitative bound on the unrestricted risk gain (Theorem 3): on any nonexceptional band
`Band (arctan (b² / 2)) h m r` with first improving degree `d = 2 m h + 3`, every rule incurs
loss at least `(1 + b² / 2)² - 4 π / (m⁴ h³)` at some point on the sphere. The possible gain
over the best linear rule is at most `4 π / (m⁴ h³) ≤ 32 π / (d - 3)³`. -/
theorem gain_bound :
    ∀ (b : ℝ), 0 < b ^ 2 → b ^ 2 < 2 → ∀ (h m : ℕ) (r : ℝ),
      Band (arctan (b ^ 2 / 2)) h m r → ∀ Q : Rule,
        ∃ x, onSphere x ∧
          (1 + b ^ 2 / 2) ^ 2 - totalRisk b Q x ≤ 4 * π / ((m : ℝ) ^ 4 * (h : ℝ) ^ 3) ∧
          (1 + b ^ 2 / 2) ^ 2 - totalRisk b Q x ≤ 32 * π / ((2 * (m : ℝ) * h + 3) - 3) ^ 3 := by
  sorry

/-- Finite real cosine quadrature (Lemma 8): a positive semidefinite real Toeplitz matrix admits
nonnegative weights and angles in `[0, π / 2]` matching cosine moments `0..n`; a positive definite
Toeplitz matrix admits a positive linear quadrature charging any prescribed angle `t`. -/
theorem finite_cosine_quadrature :
    (∀ (c : ℕ → ℝ) (n : ℕ), (toeplitz c n).PosSemidef →
      ∃ w θ : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, θ i ∈ Set.Icc 0 (π / 2)) ∧
        ∀ k ≤ n, (∑ i, w i * cos (2 * (k : ℝ) * θ i)) = c k) ∧
    (∀ (c : ℕ → ℝ) (n : ℕ), (toeplitz c n).PosDef → ∀ t : ℝ,
      ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
        (∀ f : ℝ → ℝ, (∀ x, f x ≤ 0) → f t < 0 → L f < 0) ∧
        ∀ k ≤ n, L (fun x => cos (2 * (k : ℝ) * x)) = c k) := by
  sorry

/-- Cleared-denominator Toeplitz moment determinant identity (Lemma 9; real proof specializing
Pastro's Laurent moments and Vinet-Zhedanov). -/
theorem moment_determinant {δ : ℝ} {n : ℕ} (hc : ∀ j < n, cos (turn δ j) ≠ 0) :
    (∏ i ∈ range (n + 1), denomFactor δ i) ^ 2 * (toeplitz (moment δ) n).det =
      triangle (pivot δ) n := by
  sorry

/-- Independent degree-seven certificate for the ordinary mean on the ball (Theorem 12,
Appendix A): among linear rules the minimax mean risk is `1 / 4`, every polynomial rule through
degree `6` has risk at least `1 / 4` at some sphere point, and a common degree-`7` polynomial
strictly reduces worst-case risk on the entire ball. -/
theorem ordinary_mean_degree_seven :
    ((∃ w : Bool → ℝ, ∀ x, inBall x → meanRisk (fun i t => w i * t) x ≤ 1 / 4) ∧
     (∀ w : Bool → ℝ, ∃ x, inBall x ∧ 1 / 4 ≤ meanRisk (fun i t => w i * t) x)) ∧
    (∀ Q : Rule, polyRule Q 6 → ∃ x, onSphere x ∧ 1 / 4 ≤ meanRisk Q x) ∧
    (∃ (Q : Rule) (E : ℝ), polyRule Q 7 ∧ (∀ t, Q false t = Q true t) ∧ E < 1 / 4 ∧
      ∀ x, inBall x → meanRisk Q x ≤ E) := by
  sorry

/-- Resonant finite-grid threshold and uniqueness (Appendix B, Lemma 13 and Proposition 14):
for every `K ≥ 1`, at `δ = π / (2 (4 K + 1))` and `b = √(2 tan δ) > 0`, the reference linear rule
is the unique minimax polynomial rule through degree `4 K` already on the sphere, and a common
polynomial of degree `4 K + 1` strictly reduces worst-case risk on the entire ball. -/
theorem resonant_grid_threshold_and_uniqueness :
    ∀ K : ℕ, 0 < K →
      let δ := π / (2 * (4 * (K : ℝ) + 1))
      let b := √(2 * tan δ)
      0 < b ∧ TotalThreshold b (1 + tan δ) ((1 + tan δ) ^ 2) (4 * K) := by
  sorry

end PolynomialDegree.Main
