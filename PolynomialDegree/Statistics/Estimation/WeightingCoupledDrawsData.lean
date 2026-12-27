module

public import PolynomialDegree.Statistics.Estimation.WeightingCoupledDrawsStatement

@[expose] public section

/-! # Geometry and risks for the two-draw example -/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

theorem convex_boundary : Convex ℝ boundary := by
  rintro d ⟨hd, ed, sd⟩ e ⟨he, ee, se⟩ a c ha hc one
  simp only [boundary, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hd i)) (mul_nonneg hc (he i)), ?_, ?_⟩
  · rw [ed, ee]
  · linear_combination a * sd + c * se + 8 * one

theorem convex_solid : Convex ℝ solid := by
  rintro d ⟨hd, d₁, d₂⟩ e ⟨he, e₁, e₂⟩ a c ha hc one
  simp only [solid, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hd i)) (mul_nonneg hc (he i)), ?_, ?_⟩
  · linear_combination a * d₁ + c * e₁ + 8 * one
  · linear_combination a * d₂ + c * e₂ + 8 * one

theorem downward (d : Fin 3 → ℝ) : d ∈ solid ↔
    (∀ i, 0 ≤ d i) ∧ ∃ e ∈ boundary, d ≤ e := by
  constructor
  · rintro ⟨hn, h, k⟩
    have upper : 8 * max (d 0) (d 1) + 7 * d 2 ≤ 8 := by
      rcases max_choice (d 0) (d 1) with eq | eq <;> rwa [eq]
    have nonneg : 0 ≤ max (d 0) (d 1) := le_max_of_le_left (hn 0)
    refine ⟨hn, ![max (d 0) (d 1), max (d 0) (d 1), (8 - 8 * max (d 0) (d 1)) / 7],
      ⟨?_, rfl, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact nonneg
      · exact nonneg
      · change 0 ≤ (8 - 8 * max (d 0) (d 1)) / 7
        linarith [hn 2]
    · simp
      ring
    · intro i
      fin_cases i <;> simp
      linarith
  · rintro ⟨hn, e, ⟨-, he, eq⟩, le⟩
    exact ⟨hn, by linarith [le 0, le 2], by linarith [le 1, le 2]⟩

theorem boundary_subset : boundary ⊆ solid :=
  fun _ h => (downward _).mpr ⟨h.1, _, h, le_rfl⟩

theorem compact_solid : IsCompact solid := by
  have box : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine box.of_isClosed_subset ?_ ?_
  · unfold solid
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
  · rintro d ⟨hn, h, k⟩ i _
    refine ⟨hn i, ?_⟩
    fin_cases i <;> simp <;> linarith [hn 0, hn 2]

theorem compact_boundary : IsCompact boundary := by
  refine compact_solid.of_isClosed_subset ?_ boundary_subset
  unfold boundary
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))

/-- A linear predictor adds a constant multiple of the observation to
its direct contribution before dividing the total by three. -/
def weights (c : ℝ) : Weights := fun _ _ => (1 + c) / 3

/-- The same scalar correction is applied in both draws. -/
def rule (f : ℝ → ℝ) : Rule :=
  fun i y => let t := y ⟨site i, Finset.mem_singleton_self _⟩; (t + f t) / 3

/-- Expected loss for the total, given two corrections. -/
def total (u v x y z : ℝ) : ℝ :=
  ((u - y - z) ^ 2 + (v - x - z) ^ 2) / 2

theorem risk_rule (f : ℝ → ℝ) (x : Fin 3 → ℝ) :
    9 * risk (rule f) x = total (f (x 0)) (f (x 1)) (x 0) (x 1) (x 2) := by
  simp [risk, rule, samplingError, expectation, site, uniformVec, Fin.sum_univ_three, total]
  ring

def coefficient (w : Weights) (i : Bool) : ℝ :=
  3 * w i ⟨site i, Finset.mem_singleton_self _⟩ - 1

theorem risk_linear (w : Weights) (x : Fin 3 → ℝ) :
    9 * risk (weighting w) x =
      total (coefficient w false * x 0) (coefficient w true * x 1) (x 0) (x 1) (x 2) := by
  have observe (i : Bool) : weighting w i (fun j => x j) =
      w i ⟨site i, Finset.mem_singleton_self _⟩ * x (site i) := by
    rw [weighting, Fintype.sum_eq_single ⟨site i, Finset.mem_singleton_self _⟩]
    intro j h
    exact (h (Subtype.ext (Finset.mem_singleton.mp j.2))).elim
  simp only [risk, samplingError, expectation, observe]
  simp [site, uniformVec, Fin.sum_univ_three, total, coefficient]
  ring

theorem risk_weights (c : ℝ) (x : Fin 3 → ℝ) :
    9 * risk (weighting (weights c)) x =
      total (c * x 0) (c * x 1) (x 0) (x 1) (x 2) := by
  rw [risk_linear]
  have eq (i : Bool) : coefficient (weights c) i = c := by unfold coefficient weights; ring
  rw [eq, eq]

end PolynomialDegree.Statistics.Estimation.CoupledDraws
