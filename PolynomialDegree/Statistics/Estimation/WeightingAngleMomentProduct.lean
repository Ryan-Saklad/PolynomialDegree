module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleProduct
public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitzStatement

@[expose] public section

/-! # Cosine moments and the row scales of the product determinant

For the angular variable of the first variation, the recurrence for
the cosine moments uses successive tangents. The diagonal scales of
the product matrix need only be nonzero. Their total product is a
square.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Finset

variable {δ : ℝ} {i j n : ℕ}

/-- The phase of the next moment quotient. -/
def turn (δ : ℝ) (j : ℕ) := (j : ℝ) * (2 * phase δ) - δ

/-- The sign of this factor decides whether the moment sequence
can be extended one step. -/
def pivot (δ : ℝ) (j : ℕ) :=
  sin (2 * ((j : ℝ) + 1) * phase δ) * cos (2 * (j : ℝ) * phase δ)

/-- The cosine moments before encountering a pole. -/
def moment (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => tan (turn δ j) * moment δ j

theorem sin_shift (x : ℝ) : sin (π/2 + x) = cos x := by rw [add_comm, sin_add_pi_div_two]

theorem cos_shift (x : ℝ) : cos (π/2 + x) = -sin x := by rw [add_comm, cos_add_pi_div_two]

theorem pivot_angle (δ : ℝ) (j : ℕ) :
    pivot δ j = cos (turn δ j) ^ 2 - sin δ ^ 2 := by
  have g : 2 * ((j : ℝ) + 1) * phase δ = π / 2 + (turn δ j - δ) := by
    unfold turn phase
    ring
  rw [pivot, g, sin_shift, show 2 * (j : ℝ) * phase δ = turn δ j + δ by
    unfold turn
    ring, cos_sub, cos_add]
  nlinarith [congrArg (fun t : ℝ => t * sin δ ^ 2) (sin_sq_add_cos_sq (turn δ j)),
    congrArg (fun t : ℝ => t * cos (turn δ j) ^ 2) (sin_sq_add_cos_sq δ)]

theorem regular (h : 0 < pivot δ j) : cos (turn δ j) ≠ 0 := by
  intro e
  rw [pivot_angle, e] at h
  nlinarith [sq_nonneg (sin δ)]


namespace Product

def entry (δ : ℝ) (n i j : ℕ) :=
  (-1 : ℝ) ^ i *
    (∏ l ∈ range j, sin (((l : ℝ) - i) * (2 * phase δ) - δ)) *
    ∏ l ∈ Ico j n, cos (((l : ℝ) - i) * (2 * phase δ) - δ)

theorem entry_step (hj : j < n) :
    cos (((j : ℝ) - i) * (2 * phase δ) - δ) * entry δ n i (j+1) =
      sin (((j : ℝ) - i) * (2 * phase δ) - δ) * entry δ n i j := by
  unfold entry
  rw [prod_range_succ, prod_eq_prod_Ico_succ_bot hj]
  ring

theorem entry_forward (hc : ∀ k < n, cos (turn δ k) ≠ 0) (h : i + j ≤ n) :
    entry δ n i (i+j) = entry δ n i i * moment δ j := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    have e := entry_step (δ := δ) (i := i) (show i+j < n by omega)
    rw [show ((↑(i+j) : ℝ) - i) * (2 * phase δ) - δ = turn δ j by
      push_cast; unfold turn; ring, ih (by omega)] at e
    rw [← Nat.add_assoc, moment, tan_eq_sin_div_cos]
    apply mul_left_cancel₀ (hc j (by omega))
    rw [e]
    have := hc j (by omega)
    field_simp


theorem reflect_arg (δ : ℝ) (h : j < i) :
    ((↑(i - (j+1)) : ℝ) - i) * (2 * phase δ) - δ = -(π / 2 + turn δ j) := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  unfold turn phase
  ring

theorem entry_back (hc : ∀ k < n, cos (turn δ k) ≠ 0) (hi : i ≤ n) (h : j ≤ i) :
    entry δ n i (i-j) = entry δ n i i * moment δ j := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    have e := entry_step (δ := δ) (i := i) (show i-(j+1) < n by omega)
    rw [reflect_arg δ h, cos_neg, sin_neg, sin_shift, cos_shift,
      show i - (j+1) + 1 = i - j by omega, ih (by omega), neg_mul, neg_mul, neg_inj] at e
    rw [moment, tan_eq_sin_div_cos]
    apply mul_left_cancel₀ (hc j (by omega))
    rw [← e]
    have := hc j (by omega)
    field_simp

theorem entry_scale (hc : ∀ k < n, cos (turn δ k) ≠ 0) (hi : i ≤ n) (hj : j ≤ n) :
    entry δ n i j = entry δ n i i * moment δ (Nat.dist i j) := by
  rcases le_total i j with hij | hij
  · rw [Nat.dist_eq_sub_of_le hij, ← entry_forward hc (by omega : i + (j-i) ≤ n)]
    congr
    omega
  · rw [Nat.dist_eq_sub_of_le_right hij, ← entry_back hc hi (by omega : i-j ≤ i)]
    congr
    omega

def factor (δ : ℝ) (n : ℕ) := ∏ j ∈ range n, cos (turn δ j)


theorem diagonal (δ : ℝ) (hi : i ≤ n) :
    entry δ n i i = factor δ i * factor δ (n-i) := by
  have hp : (∏ l ∈ range i, sin (((l : ℝ) - i) * (2 * phase δ) - δ)) =
      (-1 : ℝ) ^ i * factor δ i := by
    rw [← prod_range_reflect]
    have he (l : ℕ) (hl : l ∈ range i) :
        sin (((↑(i-1-l) : ℝ) - i) * (2 * phase δ) - δ) = (-1) * cos (turn δ l) := by
      rw [show i-1-l = i-(l+1) by omega, reflect_arg δ (mem_range.mp hl), sin_neg,
        sin_shift, neg_one_mul]
    rw [prod_congr rfl he, prod_mul_distrib, prod_const, card_range, factor]
  have hq : (∏ l ∈ Ico i n, cos (((l : ℝ) - i) * (2 * phase δ) - δ)) =
      factor δ (n-i) := by
    unfold factor
    have he := prod_Ico_add
      (fun l : ℕ => cos (((l : ℝ) - i) * (2 * phase δ) - δ)) 0 (n-i) i
    simp [Nat.sub_add_cancel hi] at he
    exact he.symm
  rw [entry, hp, hq, ← mul_assoc, ← mul_pow]
  simp

end Product

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Finset
open Product

theorem moment_determinant {δ : ℝ} {n : ℕ} (hc : ∀ j < n, cos (turn δ j) ≠ 0) :
    (∏ i ∈ range (n+1), factor δ i) ^ 2 * (toeplitz (moment δ) n).det =
      triangle (pivot δ) n := by
  have e : block n (2 * phase δ) (-δ) (-δ) =
      of fun i j => (factor δ i.val * factor δ (n-i.val)) * toeplitz (moment δ) n i j := by
    ext i j
    have h := entry_scale hc (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    rw [Product.diagonal δ (Nat.le_of_lt_succ i.isLt)] at h
    simpa only [entry, block, toeplitz, of_apply, sub_eq_add_neg] using h
  have g := congrArg Matrix.det e
  have reflected : (∏ i ∈ range (n+1), factor δ (n-i)) = ∏ i ∈ range (n+1), factor δ i :=
    prod_range_reflect (factor δ) (n+1)
  rw [block_det (by simpa [turn, sub_eq_add_neg] using hc), det_mul_column,
    Fin.prod_univ_eq_prod_range (fun i => factor δ i * factor δ (n-i)) (n+1),
    prod_mul_distrib, reflected] at g
  rw [pow_two, ← g]
  congr 1
  ext i
  simp only [pivot, sub_self, zero_sub, cos_neg, mul_comm, mul_assoc]

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
