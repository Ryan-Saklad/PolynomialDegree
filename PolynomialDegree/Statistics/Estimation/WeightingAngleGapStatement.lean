module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleCoefficientStatement

@[expose] public section

/-! # Bounds on the size of every possible gain
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- A neighboring exceptional angle provides a sphere lower bound for
the risk of any rule. Either sign of the hidden coefficient is allowed. -/
def NeighborBound : Prop :=
  ∀ ε ∈ Set.Ioo 0 (π / 4), Exceptional ε → ∀ (b : ℝ) (Q : Rule),
    ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧
      (1 + b^2/2 - (|b| - hidden ε)^2/2)^2 ≤ totalRisk b Q x

/-- If the first improving degree is `2mh+3`, then the unrestricted
gain over weighting is at most the displayed quantity, hence at most
`32π/(d−3)³`. -/
def GainBound : Prop :=
  ∀ (b : ℝ), 0 < b^2 → b^2 < 2 → ∀ (h m : ℕ) (r : ℝ),
    Band (arctan (b^2/2)) h m r → ∀ Q : Rule,
      ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧
        (1 + b^2/2)^2 - totalRisk b Q x ≤ 4 * π / ((m : ℝ)^4 * (h : ℝ)^3) ∧
        (1 + b^2/2)^2 - totalRisk b Q x ≤ 32 * π / ((2*(m : ℝ)*h+3)-3)^3

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
