module

public import PolynomialDegree.Statistics.Estimation.WeightingAnglePolynomial

@[expose] public section

/-! # A constant descent direction at resonance

At the terminal frequency, the cosine multiplying the next moment
vanishes. Eliminate the remaining harmonics in decreasing order.
The resulting common polynomial has degree at most `4K+1` and its
directional derivative is strictly negative on the entire active circle.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Polynomial

variable {δ : ℝ} {d : ℕ} {f g : ℝ → ℝ}

/-- A Fourier mode obtained by varying the same answer on both draws. -/
def Realizes (δ : ℝ) (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ variationMap δ (values p) = f

theorem Realizes.mul (h : Realizes δ d f) (a : ℝ) : Realizes δ d (a • f) := by
  obtain ⟨p, hp, e⟩ := h
  have smul : values (C a * p) = a • values p := by
    ext t
    simp [values]
  exact ⟨C a * p, (natDegree_C_mul_le _ _).trans hp, by rw [smul, map_smul, e]⟩

theorem Realizes.unscale {a : ℝ} (h : Realizes δ d (a • f)) (ha : a ≠ 0) :
    Realizes δ d f := by
  simpa only [inv_smul_smul₀ ha] using h.mul a⁻¹

theorem Realizes.sub (h : Realizes δ d f) (k : Realizes δ d g) : Realizes δ d (f - g) := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, hq, e'⟩ := k
  have diff : values (p - q) = values p - values q := by
    ext t
    simp [values]
  exact ⟨p - q, (natDegree_sub_le _ _).trans (max_le hp hq), by rw [diff, map_sub, e, e']⟩

theorem low_realizes {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k ≤ K) :
    Realizes (angle K) (4 * K + 1) (low k) := by
  have left (j : ℕ) (hj : j ≤ K) : Realizes (angle K) (4 * K + 1)
      (cos (leftFreq j * angle K) • high j + sin (leftFreq j * angle K) • low j) := by
    refine Realizes.unscale ?_ (scale_ne j)
    exact ⟨_, (wave_degree (angle K) (4 * j + 1)).trans (by omega),
      left_wave (angle_mem hK) j⟩
  induction hk using Nat.decreasingInduction with
  | self =>
    simpa only [left_terminal, sin_pi_div_two, cos_pi_div_two, zero_smul,
      one_smul, zero_add] using left K le_rfl
  | of_succ j hj ih =>
    have right : Realizes (angle K) (4 * K + 1)
        (sin (rightFreq j * angle K) • low (j+1) -
          cos (rightFreq j * angle K) • high j) := by
      refine Realizes.unscale ?_ (scale_ne j)
      exact ⟨_, (wave_degree (angle K) (4 * j + 3)).trans (by omega),
        right_wave (angle_mem hK) j⟩
    obtain ⟨al, au, bl, bu⟩ := pair_bounds hj
    have cb := cos_pos_of_mem_Ioo (x := rightFreq j * angle K) ⟨by linarith [pi_pos], bu⟩
    have sa := sin_pos_of_pos_of_lt_pi al (by linarith [pi_pos])
    have high_j : Realizes (angle K) (4 * K + 1) (high j) := by
      refine Realizes.unscale ?_ cb.ne'
      simpa only [sub_sub_cancel] using (ih.mul (sin (rightFreq j * angle K))).sub right
    refine Realizes.unscale ?_ sa.ne'
    simpa only [add_sub_cancel_left] using
      (left j (by omega)).sub (high_j.mul (cos (leftFreq j * angle K)))

theorem constant_direction {K : ℕ} (hK : 0 < K) :
    ∃ p : ℝ[X], p.natDegree ≤ 4 * K + 1 ∧
      ∀ θ : ℝ, variationMap (angle K) (values p) θ = -1 := by
  obtain ⟨p, hp, e⟩ := (low_realizes hK (Nat.zero_le K)).mul (-1)
  exact ⟨p, hp, fun θ => by rw [e]; simp [low]⟩

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
