module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitzStatement
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic

@[expose] public section

/-! # Orthogonal shift of a Toeplitz Gram family

Compare Yang and Xie, *Frequency-selective Vandermonde decomposition of
Toeplitz matrices with applications*, arXiv:1605.02431, proof of Theorem 1,
equation (6). Here a sequence of real reflections aligns the two Gram
families. This permits dependence among the vectors and treats every rank
by the same argument.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Finset Submodule
open scoped RealInnerProductSpace

/-- An orthogonal transformation can match two finite real families with
the same Gram matrix, even if their common Gram matrix is singular. -/
theorem gram_alignment {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : ι → E) (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) (s : Finset ι) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, U (x i) = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U, hU⟩ := ih
    let R := reflection (ℝ ∙ (U (x i) - y i))ᗮ
    have hn : ‖U (x i)‖ = ‖y i‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, U.inner_map_map, h]
    refine ⟨U.trans R, fun j hj => ?_⟩
    change R (U (x j)) = y j
    rcases mem_insert.mp hj with rfl | hj
    · exact reflection_sub hn
    · rw [hU j hj]
      apply reflection_mem_subspace_eq_self
      rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left]
      exact sub_eq_zero.mpr (by rw [← hU j hj, U.inner_map_map, h, hU j hj])

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- An orthogonal shift realizes all the prescribed moments up to order `n`.
No extension of the Toeplitz matrix beyond its given size is assumed. -/
theorem toeplitz_shift (c : ℕ → ℝ) (n : ℕ) (ps : (toeplitz c n).PosSemidef) :
    ∃ (U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (z : EuclideanSpace ℝ (Fin (n + 1))), ∀ k ≤ n, ⟪z, (U ^ k) z⟫ = c k := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ps.nonneg
  rw [star_eq_conjTranspose] at hA
  let v (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Aᵀ i)
  have hv (i j : Fin (n + 1)) : ⟪v i, v j⟫ = c (Nat.dist i.val j.val) := by
    unfold v
    rw [inner_matrix_col_col, ← hA]
    rfl
  have hg (i j : Fin n) : ⟪v i.castSucc, v j.castSucc⟫ = ⟪v i.succ, v j.succ⟫ := by
    rw [hv, hv, Fin.val_succ, Fin.val_succ, Nat.dist_succ_succ]
    rfl
  obtain ⟨U, hU⟩ := gram_alignment (fun i : Fin n => v i.castSucc)
    (fun i => v i.succ) hg univ
  have horbit (k : ℕ) (hk : k ≤ n) : (U ^ k) (v 0) = v ⟨k, by omega⟩ := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih (by omega)]
      exact hU ⟨k, hk⟩ (mem_univ _)
  refine ⟨U, v 0, fun k hk => ?_⟩
  rw [horbit k hk, hv, Fin.val_zero, Nat.dist_zero_left]

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

