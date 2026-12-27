module

public import PolynomialDegree.Statistics.Estimation.WeightingBallStatement
public import PolynomialDegree.Statistics.Estimation.WeightingCoupledDrawsData
public import PolynomialDegree.Statistics.Estimation.WeightingSquaresCompact

@[expose] public section

/-! # A linear risk certificate and its active circle

The ordinary mean scales squared total risk by one ninth.
We work in units of the total until the final comparison.
The parameterization of the maximizing circle is shared by the
polynomial lower bound and the perturbation giving the upper bound.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

namespace EuclideanBall

theorem convex_domain : Convex ℝ domain := by
  rintro x ⟨hx, xle⟩ y ⟨hy, yle⟩ a b ha hb hab
  simp only [domain, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    by linarith [mul_le_mul_of_nonneg_left xle ha, mul_le_mul_of_nonneg_left yle hb]⟩

theorem compact_domain : IsCompact domain := by
  have box : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine box.of_isClosed_subset ?_ ?_
  · unfold domain
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · rintro d ⟨hn, le⟩ i _
    refine ⟨hn i, ?_⟩
    fin_cases i <;> simp <;> linarith [hn 0, hn 1, hn 2]

/-- A weighting for the mean. The sole observation receives coefficient
one half, or equivalently coefficient three halves when predicting the sum. -/
def base : Rule := weighting (weights (1 / 2))

theorem base_value (x : Fin 3 → ℝ) :
    9 * risk base x = total (x 0 / 2) (x 1 / 2) (x 0) (x 1) (x 2) := by
  rw [base, risk_weights]
  unfold total
  ring

theorem slack (x : Fin 3 → ℝ) :
    9 / 4 - 9 * risk base x = 9 / 8 * (2 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) +
      1 / 8 * (2 * x 0 + 2 * x 1 - x 2) ^ 2 := by
  rw [base_value, total]
  ring

theorem base_upper (x : Fin 3 → ℝ) (hx : x ∈ squaresIn domain) : risk base x ≤ 1 / 4 := by
  have b : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2 := hx.2
  linarith [slack x, sq_nonneg (2 * x 0 + 2 * x 1 - x 2)]

def point (s t : ℝ) : Fin 3 → ℝ := ![t / 3 + s, t / 3 - s, 4 * t / 3]

theorem on_sphere {s t : ℝ} (circle : s ^ 2 + t ^ 2 = 1) :
    point s t ∈ squaresIn domain ∧
      point s t 0 ^ 2 + point s t 1 ^ 2 + point s t 2 ^ 2 = 2 := by
  have eq : point s t 0 ^ 2 + point s t 1 ^ 2 + point s t 2 ^ 2 = 2 := by
    simp [point]
    linarith
  exact ⟨⟨fun _ => sq_nonneg _, eq.le⟩, eq⟩

theorem active_circle (x : Fin 3 → ℝ) (hx : x ∈ squaresIn domain)
    (eq : risk base x = 1 / 4) :
    ∃ s t : ℝ, s ^ 2 + t ^ 2 = 1 ∧ x = point s t := by
  have b : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2 := hx.2
  have eq' := slack x
  have sphere : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 := by
    linarith [sq_nonneg (2 * x 0 + 2 * x 1 - x 2)]
  have line : 2 * x 0 + 2 * x 1 - x 2 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (2 * x 0 + 2 * x 1 - x 2) ^ 2 = 0)
  refine ⟨(x 0 - x 1) / 2, 3 * (x 0 + x 1) / 2, ?_, ?_⟩
  · rw [show x 2 = 2 * x 0 + 2 * x 1 by linarith] at sphere
    linarith
  · ext i
    fin_cases i <;> simp [point] <;> linarith

theorem risk_answers (Q : Rule) (x : Fin 3 → ℝ) :
    9 * risk Q x = ((3 * answer Q false (x 0) - (x 0 + x 1 + x 2)) ^ 2 +
      (3 * answer Q true (x 1) - (x 0 + x 1 + x 2)) ^ 2) / 2 := by
  have obs (i : Bool) : Q i (fun j => x j) = answer Q i (x (site i)) := by
    unfold answer
    congr 1
    funext j
    rw [Finset.mem_singleton.mp j.2]
  simp only [risk, samplingError, expectation, obs]
  simp [site, uniformVec, Fin.sum_univ_three]
  ring

/-- First-order change in the circle risk, divided by three, when the
sum predictor adds the same correction on both draws. -/
def variation (f : ℝ → ℝ) (s t : ℝ) :=
  ((s - t) * f (t / 3 + s) + (-s - t) * f (t / 3 - s)) / 2

end EuclideanBall

end PolynomialDegree.Statistics.Estimation.CoupledDraws
