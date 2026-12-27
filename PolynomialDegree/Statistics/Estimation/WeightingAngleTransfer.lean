module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleCoefficient
public import PolynomialDegree.Statistics.Estimation.WeightingAngleGapStatement

@[expose] public section

/-! # Transport of exceptional lower bounds to other targets

On a fixed maximizing circle all weighted totals are proportional to
one another. Rescaling both answers therefore gives a lower bound for
every coefficient from each exceptional circle.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {ε δ b : ℝ}

theorem exceptional_circle (he : ε ∈ Set.Ioo 0 (π / 4)) (ex : Exceptional ε) :
    CircleOptimal ε := by
  rcases ex with ⟨j, hj, h⟩ | ⟨h, m, hh, hm, eq⟩
  · exact circle_optimal_cycle he hj h
  obtain ⟨hp, hz⟩ := pivot_reciprocal he hh hm eq
  exact circle_optimal_closed he (Nat.succ_pos _) hp hz


theorem hidden_squared (he : ε ∈ Set.Ioo 0 (π / 4)) : hidden ε ^ 2 = 2 * tan ε := by
  have := tan_positive he
  exact sq_sqrt (by positivity)

theorem tan_lt_one (he : ε ∈ Set.Ioo 0 (π / 4)) : tan ε < 1 := by
  rw [← arctan_lt_arctan_iff, arctan_one, arctan_tan
    (by linarith [he.1, pi_pos]) (by linarith [he.2, pi_pos])]
  exact he.2

def ratio (ε b : ℝ) := (1 - tan ε + |b| * hidden ε) / (1 + tan ε)

theorem ratio_pos (he : ε ∈ Set.Ioo 0 (π / 4)) (b : ℝ) :
    0 < ratio ε b := by
  have p := sub_pos.mpr (tan_lt_one he)
  have := tan_positive he
  unfold ratio
  exact div_pos (add_pos_of_pos_of_nonneg p (mul_nonneg (abs_nonneg _) (sqrt_nonneg _)))
    (by positivity)

theorem ratio_eq (he : ε ∈ Set.Ioo 0 (π / 4)) (b : ℝ) :
    ratio ε b * (1 + tan ε) = 1 + b^2/2 - (|b| - hidden ε)^2/2 := by
  have := tan_positive he
  rw [ratio, div_mul_cancel₀ _ (by positivity)]
  linarith only [hidden_squared he, sq_abs b]

theorem circle_total (he : ε ∈ Set.Ioo 0 (π / 4)) (θ b : ℝ) :
    population ε θ 0 + population ε θ 1 + b * population ε θ 2 =
      2 * ((1 - tan ε + b * hidden ε) / (1 + tan ε)) * sin θ := by
  have := tan_positive he
  simp [population, first, second, axis, height]
  field_simp
  ring


theorem target_circle (he : ε ∈ Set.Ioo 0 (π / 4)) (θ : ℝ) :
    target ε (population ε θ) = 2 * sin θ := by
  have := tan_positive he
  rw [target, circle_total he, ← pow_two, hidden_squared he,
    show 1 - tan ε + 2 * tan ε = 1 + tan ε by ring,
    div_self (by positivity), mul_one]

theorem total_orient (b : ℝ) (Q : Rule) (x : Fin 3 → ℝ) :
    totalRisk b Q (orient b x) = totalRisk |b| Q x := by
  rw [total_risk_eq, total_risk_eq]
  by_cases h : 0 ≤ b
  · simp [orient, h, abs_of_nonneg]
  · simp [orient, h, abs_of_neg (lt_of_not_ge h)]

theorem scale_loss (he : ε ∈ Set.Ioo 0 (π / 4)) (θ b : ℝ) (Q : Rule) :
    totalRisk b Q (orient b (population ε θ)) =
      ratio ε b ^ 2 * loss ε (fun i y => Q i y / ratio ε b) (population ε θ) := by
  rw [total_orient, total_risk_eq, loss_eq, target_circle he, circle_total he]
  have nz := (ratio_pos he b).ne'
  rw [show (1 - tan ε + |b| * hidden ε) / (1 + tan ε) = ratio ε b from rfl]
  unfold answer
  field_simp

theorem neighbor_bound : NeighborBound := by
  intro ε he ex b Q
  obtain ⟨θ, lower⟩ := exceptional_circle he ex (fun i y => Q i y / ratio ε b)
  obtain ⟨mem, eq⟩ := sphere he θ
  refine ⟨_, orient_mem b mem, (orient_sq b _).trans eq, ?_⟩
  rw [scale_loss he, ← ratio_eq he, mul_pow]
  exact mul_le_mul_of_nonneg_left lower (sq_nonneg _)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
