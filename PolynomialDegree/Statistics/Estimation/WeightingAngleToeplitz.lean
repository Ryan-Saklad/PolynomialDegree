module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitzSpectrum
import Mathlib.Tactic

@[expose] public section

/-! # Positive quadrature from finite Toeplitz data

The classical Carathéodory–Fejér theorem supplies the relevant finite
trigonometric moment representation. See Yang and Xie, arXiv:1605.02431,
Theorem 1. The more general complex theorem in McBee, *Sharp rank thresholds
for multilevel Toeplitz matrices*, Hexagon 2612.01729v1, Theorem 1 and
`Pencils.vandermonde_below_threshold`, includes the one-variable case.
Here we prove the real cosine version directly with an orthogonal shift.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Finset Real

/-- Finite real Toeplitz moment representation, including zero mass. -/
theorem toeplitz_atoms : ToeplitzAtoms := by
  intro c n ps
  obtain ⟨U, z, hz⟩ := toeplitz_shift c n ps
  obtain ⟨w, θ, hw, hθ, h⟩ := orthogonal_cosine_atoms finrank_euclideanSpace_fin U z
  exact ⟨w, θ, hw, hθ, fun k hk => (h k).trans (hz k hk)⟩

private def weightedEvaluations {m : ℕ} (w θ : Fin m → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, w i * f (θ i)
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Only positive total mass and positive semidefiniteness are needed for
strict negativity on functions negative everywhere. -/
theorem toeplitz_quadrature_psd (c : ℕ → ℝ) (n : ℕ)
    (ps : (toeplitz c n).PosSemidef) (h0 : 0 < c 0) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧
      (∀ k ≤ n, L (fun x => cos (2 * (k : ℝ) * x)) = c k) := by
  obtain ⟨w, θ, hw, _, h⟩ := toeplitz_atoms c n ps
  have hm : ∑ i, w i = c 0 := by simpa using h 0 (Nat.zero_le n)
  have hp : ∃ i, 0 < w i := by
    by_contra! hn
    exact h0.not_ge (hm ▸ sum_nonpos fun i _ => hn i)
  obtain ⟨i, hi⟩ := hp
  refine ⟨weightedEvaluations w θ, fun f hf => ?_, h⟩
  change ∑ j, w j * f (θ j) < 0
  exact sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hf _).le)
    ⟨i, mem_univ _, mul_neg_of_pos_of_neg hi (hf _)⟩

/-- A positive definite Toeplitz matrix gives a nonzero positive quadrature
recovering the first `n + 1` even cosine moments. -/
theorem toeplitz_quadrature (c : ℕ → ℝ) (n : ℕ) (pd : (toeplitz c n).PosDef) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧
      (∀ k ≤ n, L (fun x => cos (2 * (k : ℝ) * x)) = c k) := by
  apply toeplitz_quadrature_psd c n pd.posSemidef
  simpa [toeplitz] using pd.diag_pos (i := 0)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

