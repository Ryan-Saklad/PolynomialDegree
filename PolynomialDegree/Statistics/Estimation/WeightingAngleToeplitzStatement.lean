module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-! # Finite real trigonometric moments

Classical Toeplitz moment representation, in the normalization used for a
first variation on a circle. Angles are halved because the frequencies are
even. Zero weights and coincident nodes are allowed.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

/-- The real symmetric Toeplitz matrix of moments of orders zero to `n`. -/
def toeplitz (c : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => c (Nat.dist i.val j.val)

/-- Nonnegative atomic representation with at most `n + 1` nodes.
This version includes singular positive semidefinite matrices. -/
def ToeplitzAtoms : Prop :=
  ∀ (c : ℕ → ℝ) (n : ℕ), (toeplitz c n).PosSemidef →
    ∃ w θ : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) ∧
      ∀ k ≤ n, (∑ i, w i * Real.cos (2 * (k : ℝ) * θ i)) = c k

/-- A positive definite matrix yields a nonzero positive quadrature on all
real-valued functions that recovers the prescribed even cosine moments. -/
def ToeplitzQuadrature : Prop :=
  ∀ (c : ℕ → ℝ) (n : ℕ), (toeplitz c n).PosDef →
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧
      (∀ k ≤ n, L (fun x => Real.cos (2 * (k : ℝ) * x)) = c k)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

