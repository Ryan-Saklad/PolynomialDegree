module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleOptimal
public import PolynomialDegree.Statistics.Estimation.WeightingAngleArithmetic
public import PolynomialDegree.Statistics.Estimation.WeightingAngleClassificationStatement

@[expose] public section

/-! # The full first-degree classification for an interior hidden coefficient
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ r : ℝ} {h m d : ℕ}

theorem optimal_of_exceptional (hd : δ ∈ Set.Ioo 0 (π / 4))
    (he : Exceptional δ) : LinearOptimal δ := by
  rcases he with ⟨h, hh, hh'⟩ | ⟨h, m, hh, hm, e⟩
  · exact linear_optimal_cycle hd hh hh'
  · exact linear_optimal_reciprocal hd hh hm e

theorem band_of_regular (hd : δ ∈ Set.Ioo 0 (π / 4))
    (he : ¬Exceptional δ) : ∃ h m r, Band δ h m r := by
  rcases pivot_cases hd with cyc | ⟨h, m, r, hh, hr, ht, hm, before, reach⟩
  · exact False.elim (he (.inl cyc))
  refine ⟨h, m, r, hh, hr, ht, hm, before, reach.lt_of_ne ?_⟩
  intro e
  have g : r = 1 / (m : ℝ) := (eq_div_iff (by positivity : (m : ℝ) ≠ 0)).mpr
    (by rw [mul_comm, ← e])
  exact he (.inr ⟨h, m, hh, hm, by rw [ht, g]⟩)

theorem first_gain_of_band (hd : δ ∈ Set.Ioo 0 (π / 4))
    (hb : Band δ h m r) : FirstGain (2*m*h+2) δ := by
  obtain ⟨hh, hr, ht, hm, before, reach⟩ := hb
  obtain ⟨hp, _, bad⟩ := pivot_arithmetic hd hh hr ht hm before reach.le
  rw [show 2*m*h+2 = 2*(m*h+1) by ring]
  exact first_gain hd (by omega) hp (bad reach)


theorem not_optimal_of_gain (g : Gain d δ) : ¬ LinearOptimal δ := by
  obtain ⟨Q, E, _, _, strict, upper⟩ := g
  intro als
  obtain ⟨x, hx, _, lower⟩ := als.2 Q
  exact (upper x hx).not_gt (strict.trans_le lower)

theorem degree_classification : DegreeClassification := by
  intro δ hd
  have nonopt : (∃ h m r, Band δ h m r) → ¬LinearOptimal δ := by
    rintro ⟨h, m, r, hb⟩
    exact not_optimal_of_gain (first_gain_of_band hd hb).2.2.2
  exact ⟨⟨fun opt => by
    by_contra he
    exact nonopt (band_of_regular hd he) opt, optimal_of_exceptional hd⟩,
    ⟨band_of_regular hd, fun hb he => nonopt hb (optimal_of_exceptional hd he)⟩,
    fun _ _ _ hb => first_gain_of_band hd hb⟩

theorem every_odd_degree : EveryOddDegree := by
  intro m hm
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let r := (2 * (m : ℝ) + 1) / (2 * (m : ℝ)^2)
  have p : 0 < 2 * (m : ℝ)^2 := by positivity
  have hr : r ∈ Set.Ioo 0 2 :=
    ⟨by unfold r; positivity, (div_lt_iff₀ p).mpr (by nlinarith)⟩
  have before : ((m : ℝ)-1) * r < 1 := by
    unfold r
    rw [← mul_div_assoc, div_lt_iff₀ p]
    nlinarith
  have reach : 1 < (m : ℝ) * r := by
    unfold r
    rw [← mul_div_assoc, lt_div_iff₀ p]
    nlinarith


  let δ := π / (4 * (1 + r))
  have hrp := hr.1
  have hd : δ ∈ Set.Ioo 0 (π/4) := by
    refine ⟨by unfold δ; positivity, ?_⟩
    exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have ht : π / (4 * δ) = (1 : ℕ) + r := by
    unfold δ
    have pp := pi_pos
    norm_num
    field_simp
  have hb : Band δ 1 m r := ⟨odd_one, hr, ht, hm, before, reach⟩
  exact ⟨δ, hd, by simpa using first_gain_of_band hd hb⟩

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
