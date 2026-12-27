module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleStatement
public import PolynomialDegree.Statistics.Estimation.WeightingBallPerturb
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! # An active circle for a random coordinate on a Euclidean ball

The best weighting and its maximizing populations have particularly
simple forms. Two residual coordinates account for the whole weighted
risk. The remaining energy is an explicit sum of squares.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ : ℝ}

def phase (δ : ℝ) := π / 4 - δ

def axis (δ : ℝ) := (1 - tan δ) / (1 + tan δ)

def height (δ : ℝ) := hidden δ / (1 + tan δ)

theorem tan_positive (h : δ ∈ Set.Ioo 0 (π / 4)) : 0 < tan δ :=
  tan_pos_of_pos_of_lt_pi_div_two h.1 (by linarith [h.2, pi_pos])

theorem phase_cos (h : δ ∈ Set.Ioo 0 (π / 4)) : 0 < cos (phase δ) := by
  unfold phase
  exact cos_pos_of_mem_Ioo ⟨by linarith [h.2, pi_pos], by linarith [h.1, pi_pos]⟩

theorem axis_cos (h : δ ∈ Set.Ioo 0 (π / 4)) :
    axis δ * cos (phase δ) = sin (phase δ) := by
  have ct := tan_positive h
  have cd : 0 < cos δ := cos_pos_of_mem_Ioo
    ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩
  unfold axis phase
  rw [cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
  have eq : tan δ * cos δ = sin δ := by rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ cd.ne']
  field_simp
  rw [← eq]
  ring

theorem axis_height (h : δ ∈ Set.Ioo 0 (π / 4)) :
    axis δ ^ 2 + 2 * height δ ^ 2 = 1 := by
  have ct := tan_positive h
  have sq : hidden δ ^ 2 = 2 * tan δ := sq_sqrt (by positivity)
  unfold axis height
  field_simp
  linear_combination 2 * sq

def first (δ θ : ℝ) := cos θ + axis δ * sin θ

def second (δ θ : ℝ) := -cos θ + axis δ * sin θ

theorem first_cos (h : δ ∈ Set.Ioo 0 (π / 4)) (θ : ℝ) :
    first δ θ * cos (phase δ) = cos (θ - phase δ) := by
  rw [first, cos_sub, ← axis_cos h]
  ring

theorem second_cos (h : δ ∈ Set.Ioo 0 (π / 4)) (θ : ℝ) :
    second δ θ * cos (phase δ) = -cos (θ + phase δ) := by
  rw [second, cos_add, ← axis_cos h]
  ring

def population (δ θ : ℝ) : Fin 3 → ℝ :=
  ![first δ θ, second δ θ, 2 * height δ * sin θ]

theorem sphere (h : δ ∈ Set.Ioo 0 (π / 4)) (θ : ℝ) :
    population δ θ ∈ squaresIn domain ∧
      population δ θ 0 ^ 2 + population δ θ 1 ^ 2 + population δ θ 2 ^ 2 = 2 := by
  have eq : population δ θ 0 ^ 2 + population δ θ 1 ^ 2 + population δ θ 2 ^ 2 = 2 := by
    simp [population, first, second]
    linear_combination 2 * sin θ ^ 2 * axis_height h + 2 * sin_sq_add_cos_sq θ
  exact ⟨⟨fun _ => sq_nonneg _, eq.le⟩, eq⟩

def contrast (x : Fin 3 → ℝ) := (x 0 - x 1) / 2

def middle (x : Fin 3 → ℝ) := (x 0 + x 1) / 2

def coordinate (δ : ℝ) (x : Fin 3 → ℝ) := axis δ * middle x + height δ * x 2

def target (δ : ℝ) (x : Fin 3 → ℝ) := x 0 + x 1 + hidden δ * x 2

theorem coordinate_eq (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ) :
    (1 + tan δ) * coordinate δ x = (1 - tan δ) * middle x + hidden δ * x 2 := by
  have ct := tan_positive h
  unfold coordinate axis height
  field_simp

theorem first_error (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ) :
    (1 + tan δ) * x 0 - target δ x = (1 + tan δ) * (contrast x - coordinate δ x) := by
  rw [mul_sub (1 + tan δ) (contrast x), coordinate_eq h]
  unfold contrast middle target
  ring

theorem second_error (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ) :
    (1 + tan δ) * x 1 - target δ x = (1 + tan δ) * (-contrast x - coordinate δ x) := by
  rw [mul_sub (1 + tan δ) (-contrast x), coordinate_eq h]
  unfold contrast middle target
  ring

theorem energy (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 =
      2 * (contrast x ^ 2 + coordinate δ x ^ 2) +
      2 * (middle x - axis δ * coordinate δ x) ^ 2 +
      (x 2 - 2 * height δ * coordinate δ x) ^ 2 := by
  have id : x 0 ^ 2 + x 1 ^ 2 = 2 * (middle x ^ 2 + contrast x ^ 2) := by
    unfold middle contrast
    ring
  have e := rfl (a := coordinate δ x)
  change coordinate δ x = axis δ * middle x + height δ * x 2 at e
  linear_combination id - 2 * coordinate δ x ^ 2 * axis_height h - 4 * coordinate δ x * e

theorem loss_eq (Q : Rule) (x : Fin 3 → ℝ) :
    loss δ Q x = ((answer Q false (x 0) - target δ x) ^ 2 +
      (answer Q true (x 1) - target δ x) ^ 2) / 2 := by
  have obs (i : Bool) : Q i (fun j => x j) = answer Q i (x (site i)) := by
    unfold answer
    congr 1
    funext j
    rw [Finset.mem_singleton.mp j.2]
  simp only [loss, samplingError, expectation, obs]
  simp [site, uniformVec, Fin.sum_univ_three, target]
  ring

theorem reference_loss (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ) :
    loss δ (reference δ) x = (1 + tan δ) ^ 2 * (contrast x ^ 2 + coordinate δ x ^ 2) := by
  rw [loss_eq]
  simp only [answer, reference, first_error h, second_error h]
  ring

theorem coordinate_population (h : δ ∈ Set.Ioo 0 (π / 4)) (θ : ℝ) :
    coordinate δ (population δ θ) = sin θ := by
  simp [coordinate, middle, population, first, second]
  linear_combination sin θ * axis_height h

theorem contrast_population (δ θ : ℝ) : contrast (population δ θ) = cos θ := by
  simp [contrast, population, first, second]

theorem reference_population (h : δ ∈ Set.Ioo 0 (π / 4)) (θ : ℝ) :
    loss δ (reference δ) (population δ θ) = (1 + tan δ) ^ 2 := by
  rw [reference_loss h, coordinate_population h, contrast_population, cos_sq_add_sin_sq, mul_one]

theorem reference_upper (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ)
    (hx : x ∈ squaresIn domain) : loss δ (reference δ) x ≤ (1 + tan δ) ^ 2 := by
  have bound : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2 := hx.2
  have le : contrast x ^ 2 + coordinate δ x ^ 2 ≤ 1 := by
    linarith [energy h x, sq_nonneg (middle x - axis δ * coordinate δ x),
      sq_nonneg (x 2 - 2 * height δ * coordinate δ x)]
  rw [reference_loss h]
  exact mul_le_of_le_one_right (sq_nonneg _) le

theorem circle_angle (s t : ℝ) (unit : s ^ 2 + t ^ 2 = 1) :
    ∃ θ : ℝ, cos θ = s ∧ sin θ = t := by
  let z := Complex.mk s t
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq z = 1 by
      simpa [Complex.normSq_apply, sq, z] using unit, Real.sqrt_one]
  refine ⟨z.arg, ?_, ?_⟩
  · have e := Complex.norm_mul_cos_arg z
    rw [hn, one_mul] at e
    exact e
  · have e := Complex.norm_mul_sin_arg z
    rw [hn, one_mul] at e
    exact e

theorem active (h : δ ∈ Set.Ioo 0 (π / 4)) (x : Fin 3 → ℝ) (hx : x ∈ squaresIn domain)
    (eq : loss δ (reference δ) x = (1 + tan δ) ^ 2) : ∃ θ, x = population δ θ := by
  have bound : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2 := hx.2
  rw [reference_loss h] at eq
  have ct := tan_positive h
  have unit : contrast x ^ 2 + coordinate δ x ^ 2 = 1 := by
    exact mul_left_cancel₀ (show (1 + tan δ) ^ 2 ≠ 0 by positivity) (by rwa [mul_one])
  have e := energy h x
  rw [unit] at e
  have m : middle x = axis δ * coordinate δ x := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (x 2 - 2 * height δ * coordinate δ x),
      sq_nonneg (middle x - axis δ * coordinate δ x)]))
  have z : x 2 = 2 * height δ * coordinate δ x := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (x 2 - 2 * height δ * coordinate δ x),
      sq_nonneg (middle x - axis δ * coordinate δ x)]))
  obtain ⟨θ, c, s⟩ := circle_angle _ _ unit
  refine ⟨θ, ?_⟩
  ext i
  fin_cases i <;> simp [population, first, second, c, s, ← m, contrast, middle, ← z] <;> ring

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
