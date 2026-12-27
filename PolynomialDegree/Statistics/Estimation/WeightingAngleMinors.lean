module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleMomentProduct
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! # The signs of the leading cosine moment minors

Sylvester's criterion is used in a form that adds one row and column.
At the last negative pivot the negative direction can be read as a
nonnegative trigonometric polynomial with negative prescribed average.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Finset

variable {δ : ℝ} {n : ℕ}

theorem scalar_psd (A : Matrix (Fin 1) (Fin 1) ℝ) (h : 0 < A.det) :
    A.PosSemidef := by
  have e : A = Matrix.diagonal (fun _ => A.det) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    simp [hi, hj]
  rw [e]
  exact PosSemidef.diagonal (fun _ => h.le)

theorem moment_hermitian (c : ℕ → ℝ) (n : ℕ) : (toeplitz c n).IsHermitian := by
  ext i j
  simp [toeplitz, Nat.dist_comm]

theorem toeplitz_pd_step {c : ℕ → ℝ} (pd : (toeplitz c n).PosDef)
    (h : 0 < (toeplitz c (n+1)).det) : (toeplitz c (n+1)).PosDef := by
  let e : Fin (n+1) ⊕ Fin 1 ≃ Fin (n+1+1) := finSumFinEquiv
  let A := toeplitz c n
  let B : Matrix (Fin (n+1)) (Fin 1) ℝ := of fun i _ => c (n+1-i.val)
  let D : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ => c 0
  have eq : (toeplitz c (n+1)).submatrix e e = fromBlocks A B Bᴴ D := by
    ext i j
    cases i <;> cases j
    · simp [e, A, toeplitz]
    · simp [e, B, toeplitz, Nat.dist]
    · simp [e, B, toeplitz, Nat.dist]
    · simp [e, D, toeplitz]
  let _ : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr pd.det_pos.ne')
  have psd : (toeplitz c (n+1)).PosSemidef := by
    rw [← posSemidef_submatrix_equiv e, eq, PosDef.fromBlocks₁₁ _ _ (show A.PosDef from pd)]
    apply scalar_psd
    rw [← det_submatrix_equiv_self e, eq, det_fromBlocks₁₁, invOf_eq_nonsing_inv] at h
    exact pos_of_mul_pos_right h pd.det_pos.le
  exact psd.posDef_iff_det_ne_zero.mpr h.ne'


theorem triangle_positive (h : ∀ j < n, 0 < pivot δ j) :
    0 < triangle (pivot δ) n := by
  apply prod_pos
  intro i hi
  apply prod_pos
  intro j hj
  exact h _ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt (mem_range.mp hi))

theorem minors_positive (h : ∀ j < n, 0 < pivot δ j) :
    0 < (toeplitz (moment δ) n).det := by
  have e := moment_determinant (fun j hj => regular (h j hj))
  have p := triangle_positive h
  rw [← e] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem moment_pd (h : ∀ j < n, 0 < pivot δ j) :
    (toeplitz (moment δ) n).PosDef := by
  induction n with
  | zero =>
    have p := minors_positive h
    exact (scalar_psd _ p).posDef_iff_det_ne_zero.mpr p.ne'
  | succ n ih =>
    exact toeplitz_pd_step (ih (fun j hj => h j (by omega))) (minors_positive h)


theorem negative_minor (hp : ∀ j < n, 0 < pivot δ j) (hc : cos (turn δ n) ≠ 0)
    (bad : pivot δ n < 0) : (toeplitz (moment δ) (n+1)).det < 0 := by
  have r (j : ℕ) (hj : j < n+1) : cos (turn δ j) ≠ 0 := by
    obtain hj | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · exact regular (hp _ hj)
    exact hc
  have e := moment_determinant r
  rw [triangle_succ, prod_range_succ (pivot δ)] at e
  have pos : 0 < ∏ j ∈ range n, pivot δ j :=
    prod_pos (fun j hj => hp _ (mem_range.mp hj))
  have p := mul_neg_of_pos_of_neg (triangle_positive hp) (mul_neg_of_pos_of_neg pos bad)
  rw [← e] at p
  exact neg_of_mul_neg_right p (sq_nonneg _)

theorem negative_direction (hp : ∀ j < n, 0 < pivot δ j) (hc : cos (turn δ n) ≠ 0)
    (bad : pivot δ n < 0) :
    ∃ x : Fin (n+2) → ℝ, x ⬝ᵥ (toeplitz (moment δ) (n+1)) *ᵥ x < 0 := by
  have neg := negative_minor hp hc bad
  by_contra! h
  have psd := PosSemidef.of_dotProduct_mulVec_nonneg (moment_hermitian (moment δ) (n+1))
    (fun x => by simpa using h x)
  exact (psd.posDef_iff_det_ne_zero.mpr neg.ne).det_pos.not_ge neg.le

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
