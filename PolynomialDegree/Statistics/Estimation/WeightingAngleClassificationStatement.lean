module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleOptimalStatement
public import PolynomialDegree.Statistics.Estimation.WeightingAngleExceptionStatement

@[expose] public section

/-! # A complete arithmetic criterion for the first improving degree

The lower index in `FirstGain` is the largest degree with the unique
linear minimizer. At every exceptional parameter no procedure improves
on that weighting.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- The odd integers and the odd integers plus positive reciprocal integers. -/
def Exceptional (δ : ℝ) : Prop :=
  (∃ h : ℕ, Odd h ∧ δ = π / (4 * (h : ℝ))) ∨
    ∃ h m : ℕ, Odd h ∧ 0 < m ∧ π / (4 * δ) = h + 1 / (m : ℝ)

/-- A nonexceptional open interval. -/
def Band (δ : ℝ) (h m : ℕ) (r : ℝ) : Prop :=
  Odd h ∧ r ∈ Set.Ioo 0 2 ∧ π / (4 * δ) = h + r ∧ 0 < m ∧
    ((m : ℝ) - 1) * r < 1 ∧ 1 < (m : ℝ) * r

/-- The unrestricted exceptional case and the full polynomial statements
on all the remaining intervals. -/
def DegreeClassification : Prop :=
  ∀ δ ∈ Set.Ioo 0 (π / 4), (LinearOptimal δ ↔ Exceptional δ) ∧
    (¬ Exceptional δ ↔ ∃ h m r, Band δ h m r) ∧
    ∀ h m r, Band δ h m r → FirstGain (2*m*h+2) δ

/-- Every odd degree from five onward arises in the fixed design. -/
def EveryOddDegree : Prop :=
  ∀ m : ℕ, 0 < m → ∃ δ ∈ Set.Ioo 0 (π / 4), FirstGain (2*m+2) δ

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
