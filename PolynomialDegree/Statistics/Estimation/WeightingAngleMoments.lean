module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleData
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-! # The moment recurrence and its continuous limit

Adjacent Fourier modes appear in the first variation of each odd
Chebyshev polynomial. Cancelling them gives two recurrences. Their
two-step quotient has a removable singularity at zero. The formula
below uses the continuous sinc function to include this endpoint.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- Alternating frequencies for the odd Chebyshev polynomials. -/
def leftFreq (k : ℕ) : ℝ := 4 * (k : ℝ) + 1

def rightFreq (k : ℕ) : ℝ := 4 * (k : ℝ) + 3

theorem left_pos (k : ℕ) : 0 < leftFreq k := by unfold leftFreq; positivity

theorem right_pos (k : ℕ) : 0 < rightFreq k := by unfold rightFreq; positivity

theorem angle_mem {K : ℕ} (hK : 0 < K) : angle K ∈ Set.Ioo 0 (π / 4) := by
  have one : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨by unfold angle; positivity, ?_⟩
  unfold angle
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

theorem angle_tendsto : Tendsto angle atTop (𝓝 0) := by
  unfold angle
  exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
    (tendsto_atTop_add_const_right _ 1 (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      tendsto_natCast_atTop_atTop)))

theorem left_terminal (K : ℕ) : leftFreq K * angle K = π / 2 := by
  unfold leftFreq angle
  field_simp

theorem pair_bounds {k K : ℕ} (h : k < K) :
    0 < leftFreq k * angle K ∧ leftFreq k * angle K < π / 2 ∧
    0 < rightFreq k * angle K ∧ rightFreq k * angle K < π / 2 := by
  have pos := (angle_mem (Nat.zero_lt_of_lt h)).1
  have r : rightFreq k < leftFreq K := by
    have le : (k : ℝ) + 1 ≤ K := by exact_mod_cast h
    unfold rightFreq leftFreq
    linarith
  have l : leftFreq k < leftFreq K := lt_trans (by unfold leftFreq rightFreq; linarith) r
  rw [← left_terminal K]
  exact ⟨mul_pos (left_pos k) pos, mul_lt_mul_of_pos_right l pos,
    mul_pos (right_pos k) pos, mul_lt_mul_of_pos_right r pos⟩

/-- Magnitudes of the even cosine moments in the limit. -/
def tailMass : ℕ → ℝ
  | 0 => 1
  | k + 1 => leftFreq k / rightFreq k * tailMass k

theorem tail_pos (k : ℕ) : 0 < tailMass k := by
  induction k with
  | zero => simp [tailMass]
  | succ k ih => exact mul_pos (div_pos (left_pos k) (right_pos k)) ih

theorem tail_diff (k : ℕ) : tailMass k - tailMass (k + 1) =
    2 * tailMass k / rightFreq k := by
  rw [tailMass]
  have pos := right_pos k
  field_simp
  unfold rightFreq leftFreq
  ring

theorem tail_decreasing (k : ℕ) : tailMass (k + 1) < tailMass k := by
  apply sub_pos.mp
  rw [tail_diff]
  exact div_pos (mul_pos (by norm_num) (tail_pos _)) (right_pos _)

theorem tail_convex (k : ℕ) :
    tailMass (k + 1) - tailMass (k + 2) < tailMass k - tailMass (k + 1) := by
  rw [tail_diff (k+1), tail_diff k]
  exact div_lt_div₀ (mul_lt_mul_of_pos_left (tail_decreasing k) (by norm_num))
    (by unfold rightFreq; push_cast; linarith)
    (mul_nonneg (by norm_num) (tail_pos k).le) (right_pos k)

/-- Moment at frequency `4k`. -/
def evenMoment (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(leftFreq k * sinc (leftFreq k * δ) * cos (rightFreq k * δ)) /
      (rightFreq k * sinc (rightFreq k * δ) * cos (leftFreq k * δ)) * evenMoment δ k

/-- Moment at frequency `4k+2`. -/
def oddMoment (δ : ℝ) (k : ℕ) :=
  -sin (leftFreq k * δ) / cos (leftFreq k * δ) * evenMoment δ k

theorem even_zero (k : ℕ) : evenMoment 0 k = (-1) ^ k * tailMass k := by
  induction k with
  | zero => simp [tailMass, evenMoment]
  | succ k ih =>
    simp only [evenMoment, tailMass, ih, mul_zero, sinc_zero, cos_zero, mul_one, pow_succ]
    ring

theorem odd_zero (k : ℕ) : oddMoment 0 k = 0 := by simp [oddMoment]

theorem even_continuous (k : ℕ) :
    ContinuousAt (fun δ => evenMoment δ k) 0 := by
  induction k with
  | zero => simp [evenMoment, continuousAt_const]
  | succ k ih =>
    simp only [evenMoment]
    refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) ih
    · fun_prop
    · fun_prop
    · simpa using (right_pos k).ne'

theorem odd_continuous (k : ℕ) : ContinuousAt (fun δ => oddMoment δ k) 0 := by
  unfold oddMoment
  exact ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
    (even_continuous k)

theorem pair_recurrence {k K : ℕ} (h : k < K) :
    cos (leftFreq k * angle K) * oddMoment (angle K) k +
        sin (leftFreq k * angle K) * evenMoment (angle K) k = 0 ∧
    sin (rightFreq k * angle K) * evenMoment (angle K) (k+1) -
        cos (rightFreq k * angle K) * oddMoment (angle K) k = 0 := by
  obtain ⟨al, au, bl, bu⟩ := pair_bounds h
  have ca := cos_pos_of_mem_Ioo (x := leftFreq k * angle K)
    ⟨by linarith [pi_pos], au⟩
  have sb := sin_pos_of_pos_of_lt_pi bl (by linarith [pi_pos])
  constructor
  · unfold oddMoment
    field_simp
    ring
  · unfold oddMoment
    rw [evenMoment]
    rw [sinc_of_ne_zero al.ne', sinc_of_ne_zero bl.ne']
    have hk := left_pos k
    have hk' := right_pos k
    have θ := (angle_mem (Nat.zero_lt_of_lt h)).1
    field_simp
    ring

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
