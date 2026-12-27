module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleClassificationStatement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-! # All real coefficients of the unobserved site

This formulation uses the original sampling risk on the ball.
The sign of the hidden coefficient may be arbitrary.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- Risk when the unknown total is `x₀ + x₁ + b x₂`. -/
def totalRisk (b : ℝ) (Q : Rule) (x : Fin 3 → ℝ) :=
  samplingError (uniformVec Bool) panel (fun _ => ![1, 1, b]) Q x

/-- Multiplication by a single coefficient on both draws. -/
def line (a : ℝ) : Rule :=
  fun i y => a * y ⟨site i, Finset.mem_singleton_self _⟩

def OptimalLine (b a E : ℝ) : Prop :=
  (∀ x ∈ squaresIn domain, totalRisk b (line a) x ≤ E) ∧
    ∀ Q : Rule, ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧
      E ≤ totalRisk b Q x

/-- Every other polynomial pair through degree `d` is strictly worse
on the sphere. A common answer through degree `d+1` is strictly better
on the entire ball. -/
def TotalThreshold (b a E : ℝ) (d : ℕ) : Prop :=
  polynomialRule (line a) d ∧
    (∀ x ∈ squaresIn domain, totalRisk b (line a) x ≤ E) ∧
    (∀ Q : Rule, polynomialRule Q d →
      ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧ E ≤ totalRisk b Q x) ∧
    (∀ Q : Rule, polynomialRule Q d → Q ≠ line a →
      ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧ E < totalRisk b Q x) ∧
    ∃ (Q : Rule) (e : ℝ), polynomialRule Q (d+1) ∧
      (∀ t, answer Q false t = answer Q true t) ∧
      e < E ∧ ∀ x ∈ squaresIn domain, totalRisk b Q x ≤ e


/-- Complete characterization for the weighted three-site total. -/
def TotalClassification : Prop :=
  ∀ b : ℝ,
    (b = 0 → OptimalLine b 1 1) ∧
    (2 ≤ b ^ 2 → OptimalLine b 2 (2 * b ^ 2)) ∧
    (0 < b ^ 2 → b ^ 2 < 2 →
      let δ := arctan (b ^ 2 / 2)
      let a := 1 + b ^ 2 / 2
      (OptimalLine b a (a ^ 2) ↔ Exceptional δ) ∧
      (¬ Exceptional δ ↔ ∃ h m r, Band δ h m r) ∧
      ∀ h m r, Band δ h m r → TotalThreshold b a (a ^ 2) (2*m*h+2))

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
