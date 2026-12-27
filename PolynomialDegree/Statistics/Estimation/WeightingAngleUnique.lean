module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleGrid
public import PolynomialDegree.Statistics.Estimation.WeightingAngleLow
public import PolynomialDegree.Statistics.Estimation.WeightingAngleUniqueStatement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

@[expose] public section

/-! # Uniqueness of the optimal polynomial rule on the active circle

A distribution attaining the moment constraints has positive mass at the first
4K grid points. The quadratic term in the risk forces any competing minimizer
to have the reference values at these observations and their negatives.
The extra observation from reflection completes a Vandermonde system.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Finset
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {K : ℕ}

private def gridAngle (K i : ℕ) := π / 4 + π / (4 * (K : ℝ) + 1) * i

private lemma grid_difference (K i : ℕ) :
    gridAngle K i - phase (angle K) = (2 * (i : ℝ) + 1) * angle K := by
  unfold gridAngle phase angle
  field_simp
  ring

private lemma observed_injective (hK : 0 < K) :
    Function.Injective (fun i : Fin (4 * K + 1) => first (angle K) (gridAngle K i)) := by
  have pos := (angle_mem hK).1
  have term := left_terminal K
  unfold leftFreq at term
  have mem (i : Fin (4 * K + 1)) : (2 * (i : ℝ) + 1) * angle K ∈ Set.Icc 0 π := by
    have h' : (i : ℝ) ≤ 4 * K := by exact_mod_cast Nat.le_of_lt_succ i.2
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right h' pos.le]⟩
  intro i j same
  have e := congrArg (fun x => x * cos (phase (angle K))) same
  simp only [first_cos (angle_mem hK), grid_difference] at e
  have ej := mul_right_cancel₀ pos.ne' (injOn_cos (mem i) (mem j) e)
  apply Fin.ext
  exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)

private lemma last_observed (hK : 0 < K) :
    first (angle K) (gridAngle K (4 * K)) = -first (angle K) (gridAngle K 0) := by
  apply mul_right_cancel₀ (phase_cos (angle_mem hK)).ne'
  rw [neg_mul, first_cos (angle_mem hK), first_cos (angle_mem hK), grid_difference,
    grid_difference, ← cos_pi_sub]
  congr 1
  have term := left_terminal K
  unfold leftFreq at term
  push_cast
  linear_combination 2 * term

theorem answer_of_injective {d : ℕ} {Q : Rule} (hd : 1 ≤ d) (hQ : polynomialRule Q d)
    (i : Bool) {f : Fin (d+1) → ℝ} (hf : Function.Injective f) (s : ℝ)
    (h : ∀ j, answer Q i (f j) = s * f j) : ∀ x, answer Q i x = s * x := by
  obtain ⟨a, ha⟩ := hQ i
  let one : Fin (d + 1) := ⟨1, by omega⟩
  let b : Fin (d + 1) → ℝ := Pi.single one s
  have hb (x : ℝ) : (∑ j, b j * x ^ (j : ℕ)) = s * x := by
    rw [sum_eq_single one]
    · simp [b, one]
    · intro j _ hj
      simp [b, Pi.single_eq_of_ne hj]
    · exact fun h => False.elim (h (mem_univ _))
  have expr (x : ℝ) :
      (∑ j, (a - b) j * x ^ (j : ℕ)) = answer Q i x - s * x := by
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, ha, hb]
  have eq : a - b = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf
    intro j
    rw [expr]
    apply sub_eq_zero.mpr
    exact h j
  intro x
  rw [ha, sub_eq_zero.mp eq, hb]

private lemma answer_of_nodes {Q : Rule} (hK : 0 < K) (hQ : polynomialRule Q (4 * K))
    (i : Bool) (h : ∀ j < 4 * K,
      let z := first (angle K) (gridAngle K j)
      answer Q i z = (1 + tan (angle K)) * z ∧
      answer Q i (-z) = (1 + tan (angle K)) * (-z)) :
    ∀ x, answer Q i x = (1 + tan (angle K)) * x := by
  refine answer_of_injective (by omega) hQ i (observed_injective hK) _ ?_
  intro j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
  · exact (h j hj).1
  · simp only [hj, last_observed hK]
    exact (h 0 (by omega)).2

private lemma supported_quadrature (hK : 0 < K) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ → ℝ, (∀ x, f x ≤ 0) → L f = 0 → ∀ i < 4 * K, f (gridAngle K i) = 0) ∧
      L (fun _ => 1) = 1 ∧
      (∀ k < K, L (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = oddMoment (angle K) k) ∧
      (∀ k < K, L (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) =
        evenMoment (angle K) (k + 1)) := by
  obtain ⟨last, first⟩ := grid_positive K hK
  have nonneg (i : ℕ) (hi : i < 4 * K + 1) : 0 ≤ density K (gridAngle K i) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (first i h).le
    · exact last.ge
  obtain ⟨L, form, _, moments⟩ := shifted_quadrature_eval K (oddMoment (angle K))
    (fun k => evenMoment (angle K) (k + 1)) (density K) (fun _ => rfl)
    nonneg (by simpa using first 0 (by omega))
  refine ⟨L, ?_, moments⟩
  intro f hf hz i hi
  by_contra ne
  have bad : (∑ j ∈ range (4 * K + 1), density K (gridAngle K j) * f (gridAngle K j)) < 0 := by
    refine Finset.sum_neg' (fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (nonneg j (mem_range.mp hj)) (hf _)) ?_
    exact ⟨i, mem_range.mpr (by omega), mul_neg_of_pos_of_neg (first i hi)
      (lt_of_le_of_ne (hf _) ne)⟩
  rw [form] at hz
  exact (div_neg_of_neg_of_pos bad (show 0 < 4 * (K : ℝ) + 1 by positivity)).ne hz

theorem direction_nonpos {δ : ℝ} (h : δ ∈ Set.Ioo 0 (π / 4)) (Q : Rule) (θ : ℝ)
    (bound : loss δ Q (population δ θ) ≤ (1 + tan δ) ^ 2) :
    directionAt δ Q θ ≤ 0 ∧ (directionAt δ Q θ = 0 →
      correction δ Q false (first δ θ) = 0 ∧ correction δ Q true (second δ θ) = 0) := by
  have eq := expansion h Q (population δ θ)
  rw [reference_population h, coordinate_population h, contrast_population] at eq
  change loss δ Q (population δ θ) = _ + (1 + tan δ) *
    ((cos θ - sin θ) * correction δ Q false (first δ θ) +
      (-cos θ - sin θ) * correction δ Q true (second δ θ)) +
    (correction δ Q false (first δ θ) ^ 2 + correction δ Q true (second δ θ) ^ 2) / 2 at eq
  have left := sq_nonneg (correction δ Q false (first δ θ))
  have right := sq_nonneg (correction δ Q true (second δ θ))
  have joint : 4 * (1 + tan δ) * directionAt δ Q θ +
      correction δ Q false (first δ θ) ^ 2 + correction δ Q true (second δ θ) ^ 2 ≤ 0 := by
    unfold directionAt
    linarith only [eq, bound]
  constructor
  · have ct := tan_positive h
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (1 + tan δ) by positivity)
    rw [mul_zero]
    linarith only [joint, left, right]
  · intro he
    rw [he, mul_zero, zero_add] at joint
    exact ⟨sq_eq_zero_iff.mp (by linarith only [left, right, joint]),
      sq_eq_zero_iff.mp (by linarith only [left, right, joint])⟩

theorem symmetrized_zero {δ : ℝ} (h : δ ∈ Set.Ioo 0 (π / 4)) (Q : Rule)
    (bound : ∀ θ, loss δ Q (population δ θ) ≤ (1 + tan δ) ^ 2) (θ : ℝ)
    (hz : variationMap δ (oddMap (correction δ Q false + correction δ Q true)) θ = 0)
    (i : Bool) :
    correction δ Q i (first δ θ) = 0 ∧ correction δ Q i (-first δ θ) = 0 := by
  rw [symmetrize] at hz
  obtain ⟨a, za⟩ := direction_nonpos h Q θ (bound _)
  obtain ⟨b, zb⟩ := direction_nonpos h Q (π - θ) (bound _)
  obtain ⟨c, zc⟩ := direction_nonpos h Q (θ + π) (bound _)
  obtain ⟨d, zd⟩ := direction_nonpos h Q (-θ) (bound _)
  cases i
  · refine ⟨(za (by linarith only [a, b, c, d, hz])).1, ?_⟩
    rw [show -first δ θ = first δ (θ + π) by simp [first]; ring]
    exact (zc (by linarith only [a, b, c, d, hz])).1
  · rw [show -first δ θ = second δ (-θ) by simp [first, second]; ring,
      show first δ θ = second δ (π - θ) by simp [first, second]]
    exact ⟨(zb (by linarith only [a, b, c, d, hz])).2,
      (zd (by linarith only [a, b, c, d, hz])).2⟩

/-- The active sphere alone determines the minimizer as a function of the
observation, even at inputs outside the ball. -/
theorem minimizer_unique : UniqueMinimizer := by
  intro K hK Q hQ bound
  have h := angle_mem hK
  have good (θ : ℝ) : loss (angle K) Q (population (angle K) θ) ≤ (1 + tan (angle K)) ^ 2 :=
    bound _ (sphere h θ).1 (sphere h θ).2
  obtain ⟨L, supp, one, odd, even⟩ := supported_quadrature hK
  have tests := tests_of_moments hK le_rfl le_rfl L one odd even
  let J := (L.comp (variationMap (angle K))).comp oddMap
  have powers := powers_of_waves h J (d := 4 * K) tests
  let F := variationMap (angle K)
    (oddMap (correction (angle K) Q false + correction (angle K) Q true))
  have mean : L F = 0 := by
    change J (correction (angle K) Q false + correction (angle K) Q true) = 0
    have hd : 1 ≤ 4 * K := by omega
    rw [map_add, correction_zero hd hQ J powers, correction_zero hd hQ J powers, add_zero]
  have nonpos (θ : ℝ) : F θ ≤ 0 := by
    have e (x : ℝ) := (direction_nonpos h Q x (good x)).1
    unfold F
    rw [symmetrize]
    exact add_nonpos (add_nonpos (add_nonpos (e _) (e _)) (e _)) (e _)
  have vanish := supp F nonpos mean
  have all (i : Bool) (x : ℝ) : answer Q i x = (1 + tan (angle K)) * x := by
    refine answer_of_nodes hK hQ i ?_ x
    intro j hj
    obtain ⟨l, r⟩ := symmetrized_zero h Q good (gridAngle K j) (vanish j hj) i
    exact ⟨sub_eq_zero.mp l, sub_eq_zero.mp r⟩
  funext i y
  let a : ↥(panel i) := ⟨site i, Finset.mem_singleton_self _⟩
  calc Q i y = answer Q i (y a) := by
        unfold answer
        congr 1
        funext j
        have he : j = a := Subtype.ext (Finset.mem_singleton.mp j.2)
        rw [he]
    _ = reference (angle K) i y := all i (y a)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
