module

public import PolynomialDegree.Statistics.Estimation.WeightingBallStatement

@[expose] public section

/-! # No fixed degree suffices to improve a weighting

Hold the Euclidean ball, observations, draw probabilities and two
observed target coefficients fixed. Only the hidden coefficient varies.
A polynomial procedure improves on the optimal weighting, although no
prescribed degree works for all instances.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- The parameter controlling the hidden coefficient. -/
def angle (K : ℕ) : ℝ := π / (2 * (4 * (K : ℝ) + 1))

/-- The coefficient of the never observed site. -/
def hidden (δ : ℝ) := √(2 * tan δ)

/-- A fixed Euclidean ball, with a varying linear target. -/
def loss (δ : ℝ) (Q : Rule) (x : Fin 3 → ℝ) :=
  samplingError (uniformVec Bool) panel (fun _ => ![1, 1, hidden δ]) Q x

/-- Multiply the sole observation by one plus the tangent. -/
def reference (δ : ℝ) : Rule :=
  fun i y => (1 + tan δ) * y ⟨site i, Finset.mem_singleton_self _⟩

/-- The reference is minimax among all rules of the prescribed degree.
An adversarial population on the sphere suffices for each competitor. -/
def NoGain (d : ℕ) (δ : ℝ) : Prop :=
  (∀ x ∈ squaresIn domain, loss δ (reference δ) x ≤ (1 + tan δ) ^ 2) ∧
  ∀ Q : Rule, polynomialRule Q d → ∃ x ∈ squaresIn domain,
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧ (1 + tan δ) ^ 2 ≤ loss δ Q x

/-- A common polynomial on both draws achieves a uniform strict gain. -/
def Gain (d : ℕ) (δ : ℝ) : Prop :=
  ∃ (Q : Rule) (E : ℝ), polynomialRule Q d ∧
    (∀ t, answer Q false t = answer Q true t) ∧
    E < (1 + tan δ) ^ 2 ∧ ∀ x ∈ squaresIn domain, loss δ Q x ≤ E

/-- For every degree bound, all sufficiently large members of the
explicit family require a higher degree for a strict gain. -/
def UnboundedDegree : Prop :=
  ∀ d : ℕ, ∀ᶠ K : ℕ in Filter.atTop,
    0 < hidden (angle K) ∧ NoGain (max d 1) (angle K) ∧ Gain (4 * K + 1) (angle K)

/-- The first improving polynomial degree is exactly `4K+1`. -/
def ExactThreshold : Prop :=
  ∀ K : ℕ, 0 < K → 0 < hidden (angle K) ∧
    NoGain (4 * K) (angle K) ∧ Gain (4 * K + 1) (angle K)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
