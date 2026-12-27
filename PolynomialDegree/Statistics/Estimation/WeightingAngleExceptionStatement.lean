module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleStatement

@[expose] public section

/-! # Global optimality of the linear rule against unrestricted procedures -/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- The reference attains its minimax value against arbitrary functions on
the two observations. A witness on the sphere suffices for each competitor. -/
def LinearOptimal (δ : ℝ) : Prop :=
  (∀ x ∈ squaresIn domain, loss δ (reference δ) x ≤ (1 + tan δ) ^ 2) ∧
  ∀ Q : Rule, ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧
    (1 + tan δ) ^ 2 ≤ loss δ Q x

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
