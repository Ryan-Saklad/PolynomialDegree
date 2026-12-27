module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # Variation of the hidden coefficient over an interval of fixed degree
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {ε δ x y r : ℝ} {h m : ℕ}

theorem tan_diff_le (hd : δ ∈ Set.Ioo 0 (π / 4)) (he : ε ∈ Set.Ioo 0 (π / 4))
    (de : δ ≤ ε) : tan ε - tan δ ≤ 2 * (ε - δ) := by
  have low {t : ℝ} (ht : t ∈ Set.Ioo 0 (π / 4)) : √2 / 2 ≤ cos t := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [pi_pos]) ht.2.le
  have min : 1/2 ≤ cos ε * cos δ := by
    have sq := mul_le_mul (low he) (low hd) (by positivity)
      (le_trans (by positivity) (low he))
    linarith only [sq, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have id : (tan ε - tan δ) * (cos ε * cos δ) = sin (ε - δ) := by
    have p : 0 < cos ε := lt_of_lt_of_le (by positivity) (low he)
    have q : 0 < cos δ := lt_of_lt_of_le (by positivity) (low hd)
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub]
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < cos ε * cos δ by linarith)
  rw [id]
  exact (sin_le (sub_nonneg.mpr de)).trans (by
    linarith only [mul_le_mul_of_nonneg_left min (sub_nonneg.mpr de)])


theorem hidden_diff_sq (hd : δ ∈ Set.Ioo 0 (π / 4)) (he : ε ∈ Set.Ioo 0 (π / 4))
    (de : δ < ε) :
    (hidden δ - hidden ε)^2 ≤ 2 * (ε - δ)^2 / δ := by
  have sd := hidden_squared hd
  have se := hidden_squared he
  have td := tan_lt_tan_of_nonneg_of_lt_pi_div_two hd.1.le (by linarith [he.2, pi_pos]) de
  have low : 8 * δ ≤ (hidden δ + hidden ε)^2 := by
    have le : hidden δ ≤ hidden ε := sqrt_le_sqrt (by linarith)
    have h0 : 0 ≤ hidden δ := sqrt_nonneg _
    have p := le_tan hd.1.le (by linarith [hd.2, pi_pos])
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * hidden δ)
      (by linarith : 2 * hidden δ ≤ hidden δ + hidden ε) 2, p, sd]
  have factor : (hidden δ + hidden ε)^2 * (hidden δ - hidden ε)^2 ≤
      (4 * (ε - δ)) ^ 2 := by
    rw [← mul_pow, show (hidden δ + hidden ε) * (hidden δ - hidden ε) =
      -(2 * (tan ε - tan δ)) by linarith only [sd, se], neg_sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith [tan_diff_le hd he de.le]) 2
  rw [le_div_iff₀ hd.1]
  linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg (hidden δ - hidden ε)), factor]

def parameter (x : ℝ) := π / (4*x)

theorem parameter_mem (hx : 1 < x) : parameter x ∈ Set.Ioo 0 (π/4) := by
  have px : 0 < x := by linarith
  exact ⟨by unfold parameter; positivity,
    div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)⟩


theorem hidden_parameter (hx : 1 < x) (hxy : x < y) :
    (hidden (parameter y) - hidden (parameter x))^2 ≤
      π / 2 * (y - x)^2 / (x^2 * y) := by
  have px : 0 < x := by linarith
  have py := px.trans hxy
  have ord : parameter y < parameter x :=
    div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
  apply (hidden_diff_sq (parameter_mem (hx.trans hxy)) (parameter_mem hx) ord).trans_eq
  unfold parameter
  have p := pi_pos
  field_simp
  ring

theorem interval_width (hr : r ∈ Set.Ioo 0 2) (hm : 1 ≤ x) (step : x = 1 ∨ 2 ≤ x) (before : (x - 1) * r < 1)
    (reach : 1 < x * r) : 0 < r - 1 / x ∧ r - 1 / x ≤ 2 / x^2 := by
  have px : 0 < x := by linarith
  have mr : x * r < 2 := by
    rcases lt_or_ge r 1 with low | high
    · linarith
    rcases step with rfl | hx
    · simpa using hr.2
    nlinarith
  constructor
  · rw [sub_pos, div_lt_iff₀ px, mul_comm]
    exact reach
  · rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_lt_mul_of_pos_left before px]

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
