module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleMoments
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

@[expose] public section

/-! # Adjacent modes in the first variation

Multiply the observed coordinate by the phase cosine and apply a
Chebyshev polynomial. On the active circle, the two observations are
opposite angular shifts. An odd polynomial of this form varies the
risk in exactly two adjacent even Fourier modes.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Polynomial Polynomial.Chebyshev

variable {δ : ℝ}

def variationMap (δ : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f θ := ((cos θ - sin θ) * f (first δ θ) +
    (-cos θ - sin θ) * f (second δ θ)) / 2
  map_add' := by intro f g; ext θ; simp only [Pi.add_apply]; ring
  map_smul' := by intro c f; ext θ; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

theorem variation_apply (f : ℝ → ℝ) (θ : ℝ) :
    variationMap δ f θ = ((cos θ - sin θ) * f (first δ θ) +
      (-cos θ - sin θ) * f (second δ θ)) / 2 := rfl

def wave (δ : ℝ) (n : ℕ) : ℝ[X] := (T ℝ n).comp (X * C (cos (phase δ)))

def values (p : ℝ[X]) (x : ℝ) := p.eval x

theorem wave_degree (δ : ℝ) (n : ℕ) : (wave δ n).natDegree ≤ n := by
  have le : (X * C (cos (phase δ))).natDegree ≤ 1 :=
    (natDegree_mul_le).trans (by simp)
  rw [wave, natDegree_comp, natDegree_T]
  simpa using Nat.mul_le_mul_left n le

theorem wave_value (n : ℕ) (v : ℝ) :
    values (wave δ n) v = (T ℝ n).eval (v * cos (phase δ)) := by
  simp only [values, wave, eval_comp, eval_mul, eval_X, eval_C]

theorem wave_sign (n : ℕ) (v : ℝ) :
    values (wave δ n) (-v) = (-1) ^ n * values (wave δ n) v := by
  rw [wave_value, wave_value, neg_mul, T_eval_neg, Int.cast_negOnePow_natCast]

theorem wave_first (h : δ ∈ Set.Ioo 0 (π / 4)) (n : ℕ) (θ : ℝ) :
    values (wave δ n) (first δ θ) = cos (n * (θ - phase δ)) := by
  rw [wave_value, first_cos h, T_real_cos]
  norm_cast

theorem wave_second (h : δ ∈ Set.Ioo 0 (π / 4)) {n : ℕ} (hn : Odd n) (θ : ℝ) :
    values (wave δ n) (second δ θ) = -cos (n * (θ + phase δ)) := by
  rw [wave_value, second_cos h, T_eval_neg, Int.cast_negOnePow_natCast,
    hn.neg_one_pow, T_real_cos, neg_one_mul]
  norm_cast

theorem pair_identity (h : δ ∈ Set.Ioo 0 (π / 4)) {n : ℕ} (hn : Odd n) (θ : ℝ) :
    variationMap δ (values (wave δ n)) θ =
      (cos (n * phase δ) + sin (n * phase δ)) / 2 * cos (((n : ℝ) + 1) * θ) +
      (cos (n * phase δ) - sin (n * phase δ)) / 2 * cos (((n : ℝ) - 1) * θ) := by
  rw [variation_apply, wave_first h, wave_second h hn]
  rw [mul_sub, mul_add, add_mul (n : ℝ), sub_mul (n : ℝ), one_mul]
  rw [cos_sub, cos_add, cos_add, cos_sub]
  ring

/-- Even Fourier modes indexed in consecutive pairs. -/
def low (k : ℕ) (θ : ℝ) := cos (4 * (k : ℝ) * θ)

def high (k : ℕ) (θ : ℝ) := cos ((4 * (k : ℝ) + 2) * θ)

def scale (k : ℕ) := (-1 : ℝ) ^ k * (√2 / 2)

theorem scale_ne (k : ℕ) : scale k ≠ 0 := by
  unfold scale
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem left_phase (k : ℕ) (δ : ℝ) :
    (cos (leftFreq k * phase δ) + sin (leftFreq k * phase δ)) / 2 =
        scale k * cos (leftFreq k * δ) ∧
    (cos (leftFreq k * phase δ) - sin (leftFreq k * phase δ)) / 2 =
        scale k * sin (leftFreq k * δ) := by
  have e : leftFreq k * phase δ = k * π + (π / 4 - leftFreq k * δ) := by
    unfold leftFreq phase
    ring
  rw [e, cos_add, sin_add, cos_nat_mul_pi, sin_nat_mul_pi, cos_sub, sin_sub,
    cos_pi_div_four, sin_pi_div_four]
  unfold scale
  constructor <;> ring

theorem right_phase (k : ℕ) (δ : ℝ) :
    (cos (rightFreq k * phase δ) + sin (rightFreq k * phase δ)) / 2 =
        scale k * sin (rightFreq k * δ) ∧
    (cos (rightFreq k * phase δ) - sin (rightFreq k * phase δ)) / 2 =
        -(scale k * cos (rightFreq k * δ)) := by
  have e : rightFreq k * phase δ = k * π + (π - (π / 4 + rightFreq k * δ)) := by
    unfold rightFreq phase
    ring
  rw [e, cos_add, sin_add, cos_nat_mul_pi, sin_nat_mul_pi, cos_pi_sub, sin_pi_sub,
    cos_add, sin_add, cos_pi_div_four, sin_pi_div_four]
  unfold scale
  constructor <;> ring

theorem left_wave (h : δ ∈ Set.Ioo 0 (π / 4)) (k : ℕ) :
    variationMap δ (values (wave δ (4 * k + 1))) =
      scale k • (cos (leftFreq k * δ) • high k + sin (leftFreq k * δ) • low k) := by
  ext θ
  rw [pair_identity h (by exact ⟨2 * k, by omega⟩)]
  rw [show ((4 * k + 1 : ℕ) : ℝ) = leftFreq k by unfold leftFreq; push_cast; rfl,
    (left_phase k δ).1, (left_phase k δ).2]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, low, high, leftFreq]
  ring_nf

theorem right_wave (h : δ ∈ Set.Ioo 0 (π / 4)) (k : ℕ) :
    variationMap δ (values (wave δ (4 * k + 3))) =
      scale k • (sin (rightFreq k * δ) • low (k+1) - cos (rightFreq k * δ) • high k) := by
  ext θ
  rw [pair_identity h (by exact ⟨2 * k + 1, by omega⟩)]
  rw [show ((4 * k + 3 : ℕ) : ℝ) = rightFreq k by unfold rightFreq; push_cast; rfl,
    (right_phase k δ).1, (right_phase k δ).2]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, low, high, rightFreq, Nat.cast_succ]
  ring_nf

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
