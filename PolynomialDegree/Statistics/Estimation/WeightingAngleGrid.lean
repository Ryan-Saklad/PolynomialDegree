module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleQuadrature
public import PolynomialDegree.Statistics.Estimation.WeightingAngleResidual
import Mathlib.Tactic

@[expose] public section

/-! # Positivity from two reflections on the shifted angular grid

The cosine recurrence leaves a single highest frequency in the difference
of two reflected polynomial values. One set of sample angles kills that
frequency. Another set makes its signs alternate. The resulting recurrences
propagate positivity in opposite directions along the even and odd indices.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Finset Real

private lemma signs_from_reflection {K : ℕ} (hK : 0 < K)
    (P s c : ℕ → ℝ) {A : ℝ} (hA : 0 < A)
    (hs0 : s 0 = 0) (hs : ∀ i, 0 < i → i ≤ 2 * K → 0 < s i)
    (hc : ∀ i ≤ 2 * K, 0 < c i) (hct : c (2 * K + 1) = -c (2 * K))
    (pair : ∀ i < 2 * K, s i * P i = s (i + 1) * P (4 * K - i))
    (step : ∀ i < 2 * K,
      c (i + 2) * P (i + 2) = 2 * A * (-1 : ℝ) ^ i + c (i + 1) * P (4 * K - i))
    (start : P 0 = 2 * A + c 1 * P 1) :
    P (4 * K) = 0 ∧ ∀ i < 4 * K, 0 < P i := by
  have flip (i : ℕ) (hi : 0 < i) (h : i < 2 * K) : 0 < P i ↔ 0 < P (4 * K - i) := by
    rw [← mul_pos_iff_of_pos_left (hs i hi h.le), pair i h,
      mul_pos_iff_of_pos_left (hs (i + 1) (by omega) (by omega))]
  have odds (j : ℕ) (hj : j ≤ K - 1) : 0 < P (2 * j + 1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      apply (flip (2 * (K - 1) + 1) (by omega) (by omega)).mpr
      have h := step (2 * (K - 1) + 1) (by omega)
      rw [show 2 * (K - 1) + 1 + 2 = 2 * K + 1 by omega,
        show 2 * (K - 1) + 1 + 1 = 2 * K by omega,
        show 4 * K - (2 * (K - 1) + 1) = 2 * K + 1 by omega, hct,
        pow_add, pow_mul, neg_one_sq, one_pow, pow_one] at h
      rw [show 4 * K - (2 * (K - 1) + 1) = 2 * K + 1 by omega]
      exact pos_of_mul_pos_right (show 0 < c (2 * K) * P (2 * K + 1) by linarith)
        (hc _ le_rfl).le
    | of_succ j hj ih =>
      apply (flip (2 * j + 1) (by omega) (by omega)).mpr
      have h := step (2 * j + 1) (by omega)
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one] at h
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] at ih
      have p := mul_pos (hc (2 * j + 1 + 2) (by omega)) ih
      exact pos_of_mul_pos_right
        (show 0 < c (2 * j + 1 + 1) * P (4 * K - (2 * j + 1)) by linarith)
        (hc _ (by omega)).le
  have evens (j : ℕ) (hj : j ≤ K) : 0 < P (2 * j) := by
    induction j with
    | zero =>
      rw [mul_zero, start]
      exact add_pos (by positivity) (mul_pos (hc 1 (by omega)) (odds 0 (by omega)))
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]
      have h := step (2 * j) (by omega)
      rw [pow_mul, neg_one_sq, one_pow, mul_one] at h
      have p : 0 ≤ P (4 * K - 2 * j) := by
        have r := pair (2 * j) (by omega)
        have hs' : 0 ≤ s (2 * j) := by
          by_cases he : 2 * j = 0
          · rw [he, hs0]
          · exact (hs _ (by omega) (by omega)).le
        exact nonneg_of_mul_nonneg_right
          (r ▸ mul_nonneg hs' (ih (by omega)).le) (hs (2 * j + 1) (by omega) (by omega))
      apply pos_of_mul_pos_right _ (hc (2 * j + 2) (by omega)).le
      rw [h]
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (hc _ (by omega)).le p)
  have first (i : ℕ) (hi : i ≤ 2 * K) : 0 < P i := by
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul]
      exact evens _ (by omega)
    · exact odds _ (by omega)
  constructor
  · have h := pair 0 (by omega)
    rw [hs0, zero_mul, Nat.sub_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hs _ (by omega) (by omega)).ne'
  · intro i hi
    by_cases h : i ≤ 2 * K
    · exact first i h
    · have p := (flip (4 * K - i) (by omega) (by omega)).mp (first _ (by omega))
      rwa [show 4 * K - (4 * K - i) = i by omega] at p

private def arc (K i : ℕ) : ℝ := 2 * angle K * i

private lemma arc_succ (K i : ℕ) : arc K (i + 1) = arc K i + 2 * angle K := by
  simp [arc, mul_add]

private lemma arc_bounds {K i : ℕ} (hK : 0 < K) (hi : i ≤ 2 * K) :
    0 ≤ arc K i ∧ arc K i < π / 2 := by
  have hd := (angle_mem hK).1
  have hi' : (i : ℝ) ≤ 2 * K := by exact_mod_cast hi
  unfold arc
  refine ⟨by positivity, ?_⟩
  rw [← left_terminal K, leftFreq]
  rw [mul_right_comm]
  apply mul_lt_mul_of_pos_right _ hd
  linarith

private lemma arc_sin {K i : ℕ} (hi : 0 < i) (h : i ≤ 2 * K) :
    0 < sin (arc K i) := by
  have hK : 0 < K := by omega
  have hd := (angle_mem hK).1
  exact sin_pos_of_pos_of_lt_pi (by unfold arc; positivity)
    ((arc_bounds hK h).2.trans (half_lt_self pi_pos))

private lemma arc_cos {K i : ℕ} (hK : 0 < K) (hi : i ≤ 2 * K) :
    0 < cos (arc K i) := by
  have p := arc_bounds hK hi
  exact cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (by linarith [pi_pos]) p.1, p.2⟩

private lemma arc_end (K : ℕ) : cos (arc K (2 * K + 1)) = -cos (arc K (2 * K)) := by
  have term := left_terminal K
  unfold leftFreq at term
  rw [show arc K (2 * K + 1) = π - arc K (2 * K) by
    unfold arc
    push_cast
    linear_combination 2 * term, cos_pi_sub]

private lemma arc_pair {K i : ℕ} (hi : i ≤ 4 * K) :
    arc K (4 * K - i) = π - arc K (i + 1) := by
  have term := left_terminal K
  unfold leftFreq at term
  unfold arc
  rw [Nat.cast_sub hi]
  push_cast
  linear_combination 2 * term

private lemma density_neg (K : ℕ) (x : ℝ) : density K (-x) = density K x := by
  simp [density, mul_neg, cos_neg]

private lemma density_pi_sub (K : ℕ) (x : ℝ) : density K (π - x) = density K x := by
  have cos_eq (n : ℕ) :
      cos (2 * (n : ℝ) * (π - x)) = cos (2 * (n : ℝ) * x) := by
    rw [show 2 * (n : ℝ) * (π - x) = ((2 * n : ℕ) : ℝ) * π - 2 * (n : ℝ) * x by
      push_cast
      ring, cos_nat_mul_pi_sub, pow_mul, neg_one_sq, one_pow, one_mul]
  unfold density
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [show 4 * (k : ℝ) + 2 = 2 * ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      show 4 * (k : ℝ) + 4 = 2 * ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring, cos_eq, cos_eq]

private lemma density_flip {K i : ℕ} (hi : i ≤ 4 * K) :
    density K (π / 4 - arc K (i + 1)) = density K (π / 4 + arc K (4 * K - i)) := by
  rw [arc_pair hi, show π / 4 + (π - arc K (i + 1)) = π - -(π / 4 - arc K (i + 1)) by ring,
    density_pi_sub, density_neg]

private lemma reflect_sin {K i : ℕ} (hi : i < 2 * K) :
    sin (arc K i) * density K (π / 4 + arc K i) =
      sin (arc K (i + 1)) * density K (π / 4 + arc K (4 * K - i)) := by
  have term := left_terminal K
  unfold leftFreq at term
  have phase_zero :
      cos ((4 * (K : ℝ) + 1) * (angle K + arc K i)) = 0 := by
    rw [show (4 * (K : ℝ) + 1) * (angle K + arc K i) = i * π + π / 2 by
      unfold arc
      linear_combination (1 + 2 * (i : ℝ)) * term, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  have resid := density_residual K (angle K + arc K i)
  rw [phase_zero, mul_zero, phase,
    show angle K + arc K i - angle K = arc K i by ring,
    show angle K + arc K i + angle K = arc K (i + 1) by rw [arc_succ]; ring,
    show π / 4 - angle K + (angle K + arc K i) = π / 4 + arc K i by ring,
    show π / 4 - angle K - (angle K + arc K i) = π / 4 - arc K (i + 1) by
      rw [arc_succ]; ring,
    density_flip (by omega)] at resid
  exact sub_eq_zero.mp resid

private lemma reflect_cos (K i : ℕ) :
    cos (arc K (i + 1)) * density K (π / 4 + arc K (i + 1)) =
      -2 * ((-1 : ℝ) ^ K * evenMoment (angle K) K) * (-1) ^ i +
        cos (arc K i) * density K (π / 4 - arc K i) := by
  have term := left_terminal K
  unfold leftFreq at term
  let x := -π / 2 - angle K - arc K i
  have phase_sign : cos ((4 * (K : ℝ) + 1) * x) = -((-1 : ℝ) ^ i) := by
    rw [show (4 * (K : ℝ) + 1) * x = -(((2 * K + i + 1 : ℕ) : ℝ) * π) by
      unfold x arc
      push_cast
      linear_combination -(1 + 2 * (i : ℝ)) * term, cos_neg, cos_nat_mul_pi, pow_add,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg_one]
  have resid := density_residual K x
  have sa : sin (x - angle K) = -cos (arc K (i + 1)) := by
    rw [show x - angle K = -arc K (i + 1) - π / 2 by unfold x; rw [arc_succ]; ring,
      sin_sub_pi_div_two, cos_neg]
  have sb : sin (x + angle K) = -cos (arc K i) := by
    rw [show x + angle K = -arc K i - π / 2 by unfold x; ring,
      sin_sub_pi_div_two, cos_neg]
  rw [phase_sign, sa, sb, phase,
    show π / 4 - angle K + x = -(π / 4 + arc K (i + 1)) by unfold x; rw [arc_succ]; ring,
    show π / 4 - angle K - x = π - (π / 4 - arc K i) by unfold x; ring,
    density_neg, density_pi_sub] at resid
  linear_combination -resid

private lemma grid_start (K : ℕ) :
    density K (π / 4 + arc K 0) = 2 * ((-1 : ℝ) ^ K * evenMoment (angle K) K) +
      cos (arc K 1) * density K (π / 4 + arc K 1) := by
  have h := reflect_cos K 0
  simp only [show arc K 0 = 0 by simp [arc], cos_zero, one_mul, sub_zero, add_zero,
    pow_zero, mul_one] at h ⊢
  linear_combination -h

private lemma grid_step {K i : ℕ} (hi : i < 2 * K) :
    cos (arc K (i + 2)) * density K (π / 4 + arc K (i + 2)) =
      2 * ((-1 : ℝ) ^ K * evenMoment (angle K) K) * (-1) ^ i +
        cos (arc K (i + 1)) * density K (π / 4 + arc K (4 * K - i)) := by
  have r := reflect_cos K (i + 1)
  rw [density_flip (by omega), pow_succ (-1 : ℝ) i] at r
  convert r using 1
  ring

private lemma grid_signs (K : ℕ) (hK : 0 < K) :
    density K (π / 4 + arc K (4 * K)) = 0 ∧ ∀ i < 4 * K, 0 < density K (π / 4 + arc K i) :=
  signs_from_reflection hK (fun i => density K (π / 4 + arc K i))
    (fun i => sin (arc K i)) (fun i => cos (arc K i)) (terminal_pos K)
    (by simp [arc]) (fun _ hi hj => arc_sin hi hj) (fun _ hi => arc_cos hK hi)
    (arc_end K) (fun _ hi => reflect_sin hi) (fun _ hi => grid_step hi) (grid_start K)

/-- On the quarter-shifted grid of 4K + 1 nodes, the final density value
vanishes and all 4K preceding values are strictly positive. -/
theorem grid_positive (K : ℕ) (hK : 0 < K) :
    density K (π / 4 + π / (4 * (K : ℝ) + 1) * (4 * K : ℕ)) = 0 ∧
      ∀ i < 4 * K, 0 < density K (π / 4 + π / (4 * (K : ℝ) + 1) * i) := by
  have step : π / (4 * (K : ℝ) + 1) = 2 * angle K := by
    unfold angle
    field_simp
  rw [step]
  exact grid_signs K hK

/-- All moment equations up to frequency 4K hold for a normalized linear
functional on arbitrary real functions preserving strict pointwise negativity. -/
theorem quadrature_exact (K : ℕ) (hK : 0 < K) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧ L (fun _ => 1) = 1 ∧
      (∀ k < K, L (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = oddMoment (angle K) k) ∧
      (∀ k < K, L (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) =
        evenMoment (angle K) (k + 1)) := by
  obtain ⟨last, first⟩ := grid_positive K hK
  refine shifted_quadrature K (oddMoment (angle K)) (fun k => evenMoment (angle K) (k + 1))
    (density K) (fun _ => rfl) ?_ ?_
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (first i hi).le
    · exact last.ge
  · simpa using first 0 (by omega)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
