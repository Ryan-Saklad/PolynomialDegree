module

public import PolynomialDegree.Statistics.Estimation.WeightingCoupledDrawsStatement

@[expose] public section

/-! # The least improving polynomial degree on a Euclidean ball

Of three unknown real numbers, a fair coin reveals the first or second.
Estimate the mean. The sum of their squares is at most two. Every
degree-six rule has worst-case risk at least the best linear risk,
while a seventh-degree polynomial strictly improves it.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

namespace EuclideanBall

/-- Radius squared two in population space. -/
def domain : Set (Fin 3 → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ d 0 + d 1 + d 2 ≤ 2}

/-- The response to the sole observation on either draw. -/
def answer (Q : Rule) (i : Bool) (t : ℝ) : ℝ :=
  Q i fun _ => t

/-- Separate polynomials, each of degree at most `k`. Constants and
even powers are permitted. -/
def polynomialRule (Q : Rule) (k : ℕ) : Prop :=
  ∀ i : Bool, ∃ a : Fin (k + 1) → ℝ, ∀ t : ℝ,
    answer Q i t = ∑ j, a j * t ^ (j : ℕ)

/-- Every procedure with degree at most six has risk at least one
quarter at some population on the sphere. -/
def SixLower : Prop :=
  ∀ Q : Rule, polynomialRule Q 6 → ∃ x ∈ squaresIn domain,
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧ 1 / 4 ≤ risk Q x

/-- A single polynomial, used on both draws, strictly improves that
risk. -/
def SevenUpper : Prop :=
  ∃ (Q : Rule) (E : ℝ), polynomialRule Q 7 ∧
    (∀ t, answer Q false t = answer Q true t) ∧
    E < 1 / 4 ∧ ∀ x ∈ squaresIn domain, risk Q x ≤ E

/-- Exact threshold for polynomial improvement over all weightings. -/
def DegreeSeparation : Prop :=
  Convex ℝ domain ∧ IsCompact domain ∧ LinearValue domain (1 / 4) ∧ SixLower ∧ SevenUpper

end EuclideanBall

end PolynomialDegree.Statistics.Estimation.CoupledDraws
