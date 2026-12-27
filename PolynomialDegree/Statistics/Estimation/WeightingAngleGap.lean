module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleDistance

@[expose] public section

/-! # A degree bound for the size of the unrestricted gain

The closest lower endpoint in the arithmetic coordinate is exceptional.
Its maximizing circle furnishes the comparison population.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ b r : ℝ} {h m : ℕ}

theorem interval_distance {x y a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hx : 1 < x) (hxy : x < y) (ax : a ≤ x) (wd : y - x ≤ 2 / l^2) :
    (hidden (parameter y) - hidden (parameter x))^2 ≤
      2 * π / (l^4 * a^3) := by
  have px : 0 < x := by linarith
  have py := px.trans hxy
  apply (hidden_parameter hx hxy).trans
  calc
    _ ≤ π / 2 * (2 / l^2)^2 / (a^2 * a) := by
      apply div_le_div₀
      · positivity
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) wd 2)
          (by positivity)
      · positivity
      · exact mul_le_mul (pow_le_pow_left₀ ha.le ax 2) (ax.trans hxy.le)
          ha.le (sq_nonneg x)
    _ = _ := by field_simp

theorem band_endpoint (hd : δ ∈ Set.Ioo 0 (π / 4)) (hb : Band δ h m r) :
    ∃ ε ∈ Set.Ioo 0 (π / 4), Exceptional ε ∧
      (hidden δ - hidden ε)^2 ≤ 2 * π / ((m : ℝ)^4 * (h : ℝ)^3) := by
  obtain ⟨hh, hr, ht, hm, before, reach⟩ := hb
  have p : 0 < h := by obtain ⟨u, hu⟩ := hh; omega
  have one : 1 ≤ (h : ℝ) := by exact_mod_cast p
  have oneM : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have step : (m : ℝ) = 1 ∨ 2 ≤ (m : ℝ) := by
    exact_mod_cast (by omega : m = 1 ∨ 2 ≤ m)

  obtain ⟨diff, width⟩ := interval_width hr oneM step before reach
  have w : 0 < 1 / (m : ℝ) := by positivity
  have hx : 1 < (h : ℝ) + 1 / (m : ℝ) := by linarith
  have hxy : (h : ℝ) + 1 / (m : ℝ) < h + r := by linarith
  have pe := parameter_mem hx
  refine ⟨_, pe, .inr ⟨h, m, hh, hm, ?_⟩, ?_⟩
  · unfold parameter
    have pp := pi_pos
    field_simp
  · have eq : parameter (h+r) = δ := by
      rw [← ht, parameter]
      have pδ := hd.1
      have pp := pi_pos
      field_simp
    rw [← eq]
    exact interval_distance (by positivity) (by positivity) hx hxy (by linarith) (by linarith)

theorem decrease_bound {a d c : ℝ} (small : a ≤ 2)
    (floor : (a - d^2 / 2)^2 ≤ c) : a^2 - c ≤ 2 * d^2 := by
  linarith only [floor, mul_le_mul_of_nonneg_right small (sq_nonneg d), sq_nonneg (d^2)]

theorem gain_bound : GainBound := by
  intro b pos lt h m r band Q
  obtain ⟨ε, he, ex, close⟩ := band_endpoint (coefficient_angle pos lt) band
  rw [hidden_arctan] at close
  obtain ⟨x, hx, eq, floor⟩ := neighbor_bound ε he ex b Q
  have weak : (1 + b^2/2)^2 - totalRisk b Q x ≤ 4 * π / ((m : ℝ)^4 * (h : ℝ)^3) := by
    exact (decrease_bound (by linarith only [lt] : 1+b^2/2 ≤ 2) floor).trans
      ((mul_le_mul_of_nonneg_left close (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

  refine ⟨_, hx, eq, weak, weak.trans ?_⟩
  have hp : 0 < h := by obtain ⟨i, hi⟩ := band.1; omega
  have mp := band.2.2.2.1
  have gm : 1 ≤ (m : ℝ) := by exact_mod_cast mp
  rw [add_sub_cancel_right, show ((2:ℝ)*m*h)^3 = 8 * ((m : ℝ)^3 * (h : ℝ)^3) by ring,
    show 32 * π / (8 * ((m : ℝ)^3 * (h : ℝ)^3)) =
      4 * π / ((m : ℝ)^3 * (h : ℝ)^3) by field_simp; ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ gm (by norm_num)) (by positivity)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
