module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleStatement

@[expose] public section

/-! # Uniqueness at the degree immediately below strict improvement -/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- A polynomial procedure of degree at most 4K whose risk nowhere exceeds
the minimax value on the sphere agrees with the reference on every input.
The two draws may have different coefficients. -/
def UniqueMinimizer : Prop :=
  ∀ K : ℕ, 0 < K → ∀ Q : Rule, polynomialRule Q (4 * K) →
    (∀ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 →
      loss (angle K) Q x ≤ (1 + tan (angle K)) ^ 2) →
    Q = reference (angle K)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
