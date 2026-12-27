module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleModes
public import PolynomialDegree.Statistics.Estimation.WeightingAngleMinors

@[expose] public section

/-! # A strict gain when the last cosine moment pivot is negative

Subtracting the quadratic form from the corresponding nonnegative
trigonometric polynomial leaves a sum of centered modes. A negative
direction therefore gives strict descent at every active population.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ : ℝ} {n : ℕ}

theorem mode_dist (i j : ℕ) (θ : ℝ) :
    mode (Nat.dist i j) θ =
      cos (2 * i * θ) * cos (2 * j * θ) + sin (2 * i * θ) * sin (2 * j * θ) := by
  rw [← cos_sub, mode]
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← cos_neg (2 * i * θ - 2 * j * θ)]
    ring_nf
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    ring_nf

def centeredQuadratic (δ : ℝ) (x : Fin (n+1) → ℝ) : ℝ → ℝ :=
  ∑ i, ∑ j, (x i * x j) • centered δ (Nat.dist i.val j.val)

theorem centeredQuadratic_value (δ : ℝ) (x : Fin (n+1) → ℝ) (θ : ℝ) :
    centeredQuadratic δ x θ =
      (∑ i, x i * cos (2 * i.val * θ)) ^ 2 + (∑ i, x i * sin (2 * i.val * θ)) ^ 2 -
        x ⬝ᵥ (toeplitz (moment δ) n) *ᵥ x := by
  simp only [centeredQuadratic, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, centered,
    mode_dist, pow_two, dotProduct, mulVec, toeplitz, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring


theorem realizes_quadratic (h : δ ∈ Set.Ioo 0 (π / 4))
    (hc : ∀ j < n+1, cos (turn δ j) ≠ 0) (x : Fin (n+2) → ℝ) :
    Realizes δ (2*n+1) (centeredQuadratic δ x) := by
  unfold centeredQuadratic
  apply Realizes.sum
  intro i _
  apply Realizes.sum
  intro j _
  have le : Nat.dist i.val j.val ≤ n+1 := by unfold Nat.dist; omega
  exact (realizes_centered h (fun k hk => hc k (by omega)) (by omega)).mul _

theorem first_negative_gain (h : δ ∈ Set.Ioo 0 (π / 4)) (hp : ∀ j < n, 0 < pivot δ j)
    (bad : pivot δ n < 0) : Gain (2*n+1) δ := by
  by_cases hc : cos (turn δ n) = 0
  · exact pole_gain h hp hc
  obtain ⟨x, neg⟩ := negative_direction hp hc bad
  have reg (j : ℕ) (hj : j < n+1) : cos (turn δ j) ≠ 0 := by
    obtain hj | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · exact regular (hp _ hj)
    exact hc
  obtain ⟨p, hd, e⟩ := (realizes_quadratic h reg x).mul (-1)
  refine gain_of_descent h (by omega) p hd fun θ => ?_
  rw [e, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_neg_iff_pos, centeredQuadratic_value]
  exact sub_pos.mpr (neg.trans_le (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
