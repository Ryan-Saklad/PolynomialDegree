module

public import PolynomialDegree.Statistics.Estimation.WeightingBallData

@[expose] public section

/-! # A seventh-degree improvement on the Euclidean ball

A directional derivative strictly below zero at every active
population suffices by compactness. Coefficient matching selects
a perturbation whose derivative is a negative constant minus
a square. See Brown-Cohen, arXiv:2112.13832, Theorem 2.4 for
algorithmic comparison with the semilinear benchmark on a ball.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

namespace EuclideanBall

open Filter Topology

/-- Uniform descent from a negative first variation on the active
set. The coefficient of the first-order term may depend continuously
on the step size, thereby including higher powers of the step. -/
theorem uniform_descent {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (R : X → ℝ) (D : ℝ → X → ℝ) (b : ℝ)
    (hR : Continuous R) (hD : Continuous (fun z : ℝ × X => D z.1 z.2))
    (bound : ∀ x ∈ K, R x ≤ b) (slope : ∀ x ∈ K, R x = b → D 0 x < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, R x + t * D t x < b := by
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, D t x < 0 ∨ R x + t * D t x < b := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    rcases (bound x hx).eq_or_lt with he | he
    · exact (hD.continuousAt.eventually (gt_mem_nhds (slope x hx he))).mono
        fun _ h => Or.inl h
    · have c : Continuous (fun z : ℝ × X => R z.2 + z.1 * D z.1 z.2) :=
        (hR.comp continuous_snd).add (continuous_fst.mul hD)
      have atZero : R x + 0 * D 0 x < b := by simpa using he
      exact (c.continuousAt.eventually (gt_mem_nhds atZero)).mono fun _ h => Or.inr h
  obtain ⟨t, ht, works⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t).and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, fun x hx => ?_⟩
  rcases works x hx with h | h
  · linarith [bound x hx, mul_neg_of_pos_of_neg ht h]
  · exact h

/-- A degree-seven perturbation to the total estimate. -/
def changeAt (v : ℝ) := 1719 * v - 19305 * v ^ 3 + 56862 * v ^ 5 - 41553 * v ^ 7

theorem variation_changeAt {s t : ℝ} (circle : s ^ 2 + t ^ 2 = 1) :
    variation changeAt s t = -73 - 8816 * (s ^ 4 - s ^ 2 / 2) ^ 2 := by
  unfold variation changeAt
  linear_combination (-32737 * s ^ 6 + 15309 * s ^ 4 - 1792 * s ^ 2 + 19 * t ^ 6 +
    t ^ 4 * (3173 * s ^ 2 - 215) + t ^ 2 * (32737 * s ^ 4 - 14162 * s ^ 2 + 500) - 73) * circle

/-- Both draws use the same seventh-degree polynomial. -/
def perturbed (a : ℝ) := rule fun v => v / 2 + a * changeAt v

theorem perturbed_poly (a : ℝ) : polynomialRule (perturbed a) 7 := by
  intro i
  refine ⟨![0, 1 / 2 + 573 * a, 0, -6435 * a, 0, 18954 * a, 0, -13851 * a], fun t => ?_⟩
  simp [answer, perturbed, rule, changeAt, Fin.sum_univ_succ]
  ring

def rate (a : ℝ) (x : Fin 3 → ℝ) :=
  (x 0 / 2 - x 1 - x 2) * changeAt (x 0) +
  (x 1 / 2 - x 0 - x 2) * changeAt (x 1) +
    a * (changeAt (x 0) ^ 2 + changeAt (x 1) ^ 2) / 2

theorem risk_perturbed (a : ℝ) (x : Fin 3 → ℝ) :
    9 * risk (perturbed a) x = 9 * risk base x + a * rate a x := by
  rw [perturbed, risk_rule, base_value]
  unfold total rate
  ring

theorem rate_neg (s t : ℝ) (circle : s ^ 2 + t ^ 2 = 1) : rate 0 (point s t) < 0 := by
  have eq : rate 0 (point s t) = 3 * variation changeAt s t := by
    simp [rate, point, variation]
    ring
  rw [eq, variation_changeAt circle]
  linarith [sq_nonneg (s ^ 4 - s ^ 2 / 2)]

/-- One step size works uniformly on the full ball. -/
theorem small_step : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ squaresIn domain,
    risk (perturbed a) x < 1 / 4 := by
  have cont : Continuous (fun x => 9 * risk base x) := by
    simp_rw [base_value]
    unfold total
    fun_prop
  have hD : Continuous (fun z : ℝ × (Fin 3 → ℝ) => rate z.1 z.2) := by
    unfold rate changeAt
    fun_prop
  have upper (x : Fin 3 → ℝ) (hx : x ∈ squaresIn domain) :
      9 * risk base x ≤ 9 / 4 := by linarith [base_upper x hx]
  have neg (x : Fin 3 → ℝ) (hx : x ∈ squaresIn domain) (eq : 9 * risk base x = 9 / 4) :
      rate 0 x < 0 := by
    obtain ⟨s, t, circle, rfl⟩ := active_circle x hx (by linarith)
    exact rate_neg s t circle
  obtain ⟨a, ha, works⟩ := uniform_descent (isCompact_squaresIn compact_domain) _ _ _
    cont hD upper neg
  exact ⟨a, ha, fun x hx => by linarith [works x hx, risk_perturbed a x]⟩

/-- A uniform risk strictly below the linear value. -/
theorem sevenUpper : SevenUpper := by
  obtain ⟨a, _, works⟩ := small_step
  have ne : (squaresIn domain).Nonempty :=
    ⟨0, fun _ => sq_nonneg _, by norm_num⟩
  have cont : Continuous (fun x => 9 * risk (perturbed a) x) := by
    simp_rw [risk_perturbed, base_value]
    unfold total rate changeAt
    fun_prop
  obtain ⟨x, hx, top⟩ :=
    (isCompact_squaresIn compact_domain).exists_isMaxOn ne cont.continuousOn
  refine ⟨perturbed a, risk (perturbed a) x, perturbed_poly a, fun _ => rfl,
    works x hx, fun y hy => ?_⟩
  exact le_of_mul_le_mul_left (top hy) (by norm_num : (0 : ℝ) < 9)

end EuclideanBall

end PolynomialDegree.Statistics.Estimation.CoupledDraws
