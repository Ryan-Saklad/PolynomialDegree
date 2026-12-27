module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleData
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Finite trigonometric product determinant by column elimination

The moment quotient appearing below is a specialization of the
Laurent moments of Pastro. Here a real column elimination works
without a convergence hypothesis and handles vanishing numerators.
This is a real trigonometric specialization of Krattenthaler,
Advanced determinant calculus (1999), Lemma 3, equation 2.8.
Compare Pastro (1985), Vinet and Zhedanov (2001), and Zhedanov
(SIGMA 16 (2020), 140, equation 2.5).
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

namespace Product

open Finset

variable {n : ℕ} {ρ u v : ℝ}

def block (n : ℕ) (ρ u v : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  of fun i j => (-1 : ℝ) ^ i.val *
    (∏ l ∈ range j.val, sin (((l : ℝ) - i.val) * ρ + u)) *
    ∏ l ∈ Ico j.val n, cos (((l : ℝ) - i.val) * ρ + v)

def bidiag (n : ℕ) (ρ u v : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  of fun i => Fin.cons (if i = 0 then (1 : ℝ) else 0) fun j : Fin n =>
    (if i = j.succ then cos ((j.val : ℝ) * ρ + v) else 0) -
    (if i = j.castSucc then sin ((j.val : ℝ) * ρ + u) else 0)

theorem bidiag_det :
    (bidiag n ρ u v).det = ∏ j ∈ range n, cos ((j : ℝ) * ρ + v) := by
  have up : (bidiag n ρ u v).IsUpperTriangular := by
    intro i j h
    change j < i at h
    cases j using Fin.cases with
    | zero => simp [bidiag, h.ne']
    | succ j =>
      have hx : j.castSucc < i := Fin.castSucc_lt_succ.trans h
      simp [bidiag, h.ne', hx.ne']
  rw [det_of_isUpperTriangular up, Fin.prod_univ_succ]
  simp [bidiag, Fin.castSucc_lt_succ.ne']
  exact Fin.prod_univ_eq_prod_range (fun j => cos ((j : ℝ) * ρ + v)) n


theorem mul_first (i : Fin (n+1)) :
    (block n ρ u v * bidiag n ρ u v) i 0 = block n ρ u v i 0 := by
  simp [Matrix.mul_apply, bidiag]

theorem mixed (x a b : ℝ) :
    sin (a - x) * cos b - cos (b - x) * sin a =
      -(sin x * cos (a - b)) := by
  rw [sin_sub, cos_sub, cos_sub]
  ring

theorem difference (i : Fin (n+1)) (j : Fin n) :
    (block n ρ u v * bidiag n ρ u v) i j.succ =
      -(sin (i.val * ρ) * cos (u - v)) * ((-1 : ℝ) ^ i.val *
        (∏ l ∈ range j.val, sin (((l : ℝ) - i.val) * ρ + u)) *
        ∏ l ∈ Ico (j.val + 1) n, cos (((l : ℝ) - i.val) * ρ + v)) := by
  simp only [Matrix.mul_apply, bidiag, of_apply, Fin.cons_succ, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [block, of_apply, Fin.val_succ, Fin.val_castSucc]
  rw [prod_range_succ, prod_eq_prod_Ico_succ_bot j.isLt]
  have h := mixed (i.val * ρ) (j.val * ρ + u) (j.val * ρ + v)
  rw [show j.val * ρ + u - (j.val * ρ + v) = u - v by ring,
    show j.val * ρ + u - i.val * ρ = (j.val - (i.val : ℝ)) * ρ + u by ring,
    show j.val * ρ + v - i.val * ρ = (j.val - (i.val : ℝ)) * ρ + v by ring] at h
  rw [← h]
  ring


theorem minor :
    (block (n+1) ρ u v * bidiag (n+1) ρ u v).submatrix Fin.succ Fin.succ =
      of fun i j => (sin (((i.val : ℝ) + 1) * ρ) * cos (u - v)) *
        block n ρ (u - ρ) v i j := by
  ext i j
  rw [submatrix_apply, difference]
  simp only [block, of_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [← prod_Ico_add]
  simp only [Nat.cast_add, Nat.cast_one]
  have hp : (∏ l ∈ range j.val, sin (((l : ℝ) - (i.val + 1 : ℝ)) * ρ + u)) =
      ∏ l ∈ range j.val, sin (((l : ℝ) - i.val) * ρ + (u - ρ)) := by
    apply prod_congr rfl
    intro l _
    congr 1
    ring
  rw [hp]
  ring_nf

theorem recurrence
    (hc : ∀ j < n+1, cos ((j : ℝ) * ρ + v) ≠ 0) :
    (block (n+1) ρ u v).det =
      (∏ j ∈ range (n+1), (sin (((j : ℝ) + 1) * ρ) * cos (u - v))) *
        (block n ρ (u - ρ) v).det := by
  have nz : (∏ j ∈ range (n+1), cos ((j : ℝ) * ρ + v)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => hc j (mem_range.mp hj)
  apply mul_right_cancel₀ nz
  conv_lhs => rw [← bidiag_det (u := u), ← det_mul, det_succ_row_zero]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [mul_first, Fin.succAbove_zero, minor, det_mul_column]
    simp only [Fin.val_zero, pow_zero, one_mul, block, of_apply, prod_range_zero,
      Nat.Ico_zero_eq_range, Nat.cast_zero, sub_zero]
    rw [Fin.prod_univ_eq_prod_range (fun i => sin (((i : ℕ) + 1 : ℝ) * ρ) * cos (u - v)) (n+1)]
    ring
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    rw [difference]
    simp

end Product


def triangle (f : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range (i+1), f j

theorem triangle_succ (f : ℕ → ℝ) (n : ℕ) :
    triangle f (n+1) = triangle f n * ∏ i ∈ Finset.range (n+1), f i :=
  Finset.prod_range_succ _ n

theorem triangle_shift (f : ℕ → ℝ) (n : ℕ) :
    triangle f (n+1) = f 0 ^ (n+1) * triangle (fun i => f (i+1)) n := by
  unfold triangle
  simp_rw [Finset.prod_range_succ' f, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_range_succ' (fun i => ∏ j ∈ Finset.range i, f (j+1)) n]
  simp [mul_comm]

theorem triangle_mul (f g : ℕ → ℝ) (n : ℕ) :
    triangle (fun i => f i * g i) n = triangle f n * triangle g n := by
  simp only [triangle, Finset.prod_mul_distrib]


theorem Product.block_det {ρ u v : ℝ} {n : ℕ}
    (hc : ∀ j < n, cos ((j : ℝ) * ρ + v) ≠ 0) :
    (block n ρ u v).det =
      triangle (fun i => sin (((i : ℕ) + 1 : ℝ) * ρ) * cos (u - v - i * ρ)) n := by
  induction n generalizing u with
  | zero => simp [block, triangle]
  | succ n ih =>
    rw [recurrence hc, ih (fun j hj => hc j (by omega)), triangle_mul, triangle_mul,
      triangle_succ (fun i => sin (((i : ℕ) + 1 : ℝ) * ρ)) n,
      triangle_shift (fun i => cos (u - v - (i : ℕ) * ρ)) n]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
    simp_rw [show ∀ i : ℕ, u - v - ((i : ℝ) + 1) * ρ = u - ρ - v - i * ρ by intro; ring]
    ring

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
