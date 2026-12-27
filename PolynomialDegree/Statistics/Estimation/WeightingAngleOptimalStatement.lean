module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleStatement

@[expose] public section

/-! # The first improving degree and uniqueness of the polynomial minimizer

The uniqueness conclusion quantifies over all rules of the stated
degree. The risk comparison only needs to hold on the sphere.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

def SphereUnique (d : ℕ) (δ : ℝ) : Prop :=
  ∀ Q : Rule, polynomialRule Q d →
    (∀ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 →
      loss δ Q x ≤ (1 + tan δ) ^ 2) → Q = reference δ

/-- A strict gain first occurs at degree `d+1`, and all competitors
through degree `d` other than the reference are strictly worse. -/
def FirstGain (d : ℕ) (δ : ℝ) : Prop :=
  polynomialRule (reference δ) d ∧ NoGain d δ ∧ SphereUnique d δ ∧ Gain (d+1) δ

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
