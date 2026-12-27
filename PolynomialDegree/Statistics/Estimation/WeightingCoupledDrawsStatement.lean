module

public import PolynomialDegree.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # A three-site mean with two possible draws

Observe either of the first two numbers with equal probability, and
estimate the ordinary mean of all three. The prescribed squared radii
are coupled by two affine equalities. We also consider their downward
closure. All risks here are for the mean, one ninth of those for the sum.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

/-- Squared radii on a closed line segment. -/
def boundary : Set (Fin 3 → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ d 0 = d 1 ∧ 8 * d 0 + 7 * d 2 = 8}

/-- Squared radii in the solid below that segment. -/
def solid : Set (Fin 3 → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ 8 * d 0 + 7 * d 2 ≤ 8 ∧ 8 * d 1 + 7 * d 2 ≤ 8}

/-- The two possible site indices. -/
def site (i : Bool) : Fin 3 := if i then 1 else 0

/-- Each draw sees just its single site. -/
def panel (i : Bool) : Finset (Fin 3) := {site i}

abbrev Rule := Method fun i => ↥(panel i)

abbrev Weights := (i : Bool) → ↥(panel i) → ℝ

/-- The ordinary mean under the fair draw. -/
def risk (Q : Rule) (x : Fin 3 → ℝ) : ℝ :=
  samplingError (uniformVec Bool) panel (fun _ => uniformVec (Fin 3)) Q x

/-- An attained minimax risk over all linear weights. -/
def LinearValue (D : Set (Fin 3 → ℝ)) (v : ℝ) : Prop :=
  (∃ w : Weights, ∀ x ∈ squaresIn D, risk (weighting w) x ≤ v) ∧
  (∀ w : Weights, ∃ x ∈ squaresIn D, v ≤ risk (weighting w) x)

/-- An attained minimax risk over all rules. -/
def AllValue (D : Set (Fin 3 → ℝ)) (v : ℝ) : Prop :=
  (∃ Q : Rule, ∀ x ∈ squaresIn D, risk Q x ≤ v) ∧
  (∀ Q : Rule, ∃ x ∈ squaresIn D, v ≤ risk Q x)

/-- The two distinct exact values for the ordinary three-site mean. -/
def CoupledSeparation : Prop :=
  Convex ℝ boundary ∧ IsCompact boundary ∧
    LinearValue boundary (9 / 49) ∧ AllValue boundary (40 / 243) ∧
      (40 / 243 : ℝ) < 9 / 49

/-- Even the downward closure has a strict gap. -/
def SolidSeparation : Prop :=
  Convex ℝ solid ∧ IsCompact solid ∧
    (∀ d, d ∈ solid ↔ (∀ i, 0 ≤ d i) ∧ ∃ e ∈ boundary, d ≤ e) ∧
    LinearValue solid (9 / 49) ∧
    (∃ Q : Rule, ∀ x ∈ squaresIn solid, risk Q x ≤ 25 / 144) ∧
      (25 / 144 : ℝ) < 9 / 49

/-- The linear and unrestricted exact values agree with their respective
values on the line segment for every intermediate class of radii. -/
def SolidExact : Prop :=
  Convex ℝ solid ∧ IsCompact solid ∧
    (∀ d, d ∈ solid ↔ (∀ i, 0 ≤ d i) ∧ ∃ e ∈ boundary, d ≤ e) ∧
    ∀ D : Set (Fin 3 → ℝ), boundary ⊆ D → D ⊆ solid →
      LinearValue D (9 / 49) ∧ AllValue D (40 / 243) ∧ (40 / 243 : ℝ) < 9 / 49

end PolynomialDegree.Statistics.Estimation.CoupledDraws
