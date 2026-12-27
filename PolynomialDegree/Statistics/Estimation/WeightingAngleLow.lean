module

public import PolynomialDegree.Statistics.Estimation.WeightingAnglePolynomial

@[expose] public section

/-! # A dual certificate against arbitrary polynomial answers

The quadrature annihilates the first variation of the symmetrized
odd response. Strict improvement would make that variation negative
at every point of the circle. Separate coefficients on the two
draws and even monomials are allowed.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ : ℝ} {d K N : ℕ}

def oddMap : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f v := f v - f (-v)
  map_add' := by intro f g; ext; simp only [Pi.add_apply]; ring
  map_smul' := by intro a f; ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

theorem odd_apply (f : ℝ → ℝ) (v : ℝ) : oddMap f v = f v - f (-v) := rfl

/-- The difference from the reference on a specified draw. -/
def correction (δ : ℝ) (Q : Rule) (i : Bool) (v : ℝ) :=
  answer Q i v - (1 + tan δ) * v

def directionAt (δ : ℝ) (Q : Rule) (θ : ℝ) :=
  ((cos θ - sin θ) * correction δ Q false (first δ θ) +
    (-cos θ - sin θ) * correction δ Q true (second δ θ)) / 2

theorem symmetrize (Q : Rule) (θ : ℝ) :
    variationMap δ (oddMap (correction δ Q false + correction δ Q true)) θ =
      directionAt δ Q θ + directionAt δ Q (π - θ) +
        directionAt δ Q (θ + π) + directionAt δ Q (-θ) := by
  rw [variation_apply, odd_apply, odd_apply]
  unfold directionAt first second
  simp only [Pi.add_apply, cos_pi_sub, sin_pi_sub, cos_add_pi, sin_add_pi, cos_neg, sin_neg]
  ring_nf

theorem expansion (h : δ ∈ Set.Ioo 0 (π / 4)) (Q : Rule) (x : Fin 3 → ℝ) :
    loss δ Q x = loss δ (reference δ) x + (1 + tan δ) *
      ((contrast x - coordinate δ x) * correction δ Q false (x 0) +
        (-contrast x - coordinate δ x) * correction δ Q true (x 1)) +
      (correction δ Q false (x 0) ^ 2 + correction δ Q true (x 1) ^ 2) / 2 := by
  rw [loss_eq, loss_eq, mul_add, ← mul_assoc, ← mul_assoc (1 + tan δ),
    ← first_error h, ← second_error h]
  simp only [correction, answer, reference]
  ring

theorem negative_on_circle (h : δ ∈ Set.Ioo 0 (π / 4)) (Q : Rule) (θ : ℝ)
    (improve : loss δ Q (population δ θ) < (1 + tan δ) ^ 2) :
    directionAt δ Q θ < 0 := by
  have eq := expansion h Q (population δ θ)
  rw [reference_population h, coordinate_population h, contrast_population] at eq
  change loss δ Q (population δ θ) = _ + (1 + tan δ) *
    ((cos θ - sin θ) * correction δ Q false (first δ θ) +
      (-cos θ - sin θ) * correction δ Q true (second δ θ)) +
    (correction δ Q false (first δ θ) ^ 2 + correction δ Q true (second δ θ) ^ 2) / 2 at eq
  have ct := tan_positive h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + tan δ by positivity)
  unfold directionAt
  linarith [sq_nonneg (correction δ Q false (first δ θ)),
    sq_nonneg (correction δ Q true (second δ θ))]

theorem correction_zero {Q : Rule} (hd : 1 ≤ d) (hQ : polynomialRule Q d)
    (J : (ℝ → ℝ) →ₗ[ℝ] ℝ) (powers : ∀ j ≤ d, J (fun x => x ^ j) = 0)
    (i : Bool) : J (correction δ Q i) = 0 := by
  obtain ⟨a, ha⟩ := hQ i
  have e : correction δ Q i = (∑ j, a j • (fun x : ℝ => x ^ (j : ℕ))) -
      (1 + tan δ) • (fun x : ℝ => x ^ 1) := by
    ext x
    simp [correction, ha, Finset.sum_apply]
  rw [e, map_sub, map_sum, map_smul, powers 1 hd, smul_zero, sub_zero]
  exact Finset.sum_eq_zero fun j _ => by
    rw [map_smul, powers j (Nat.le_of_lt_succ j.2), smul_zero]

theorem no_gain_of_tests (h : δ ∈ Set.Ioo 0 (π / 4)) (hd : 1 ≤ d)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (neg : ∀ f : ℝ → ℝ, (∀ θ, f θ < 0) → L f < 0)
    (tests : ∀ j ≤ d, L (variationMap δ (oddMap (values (wave δ j)))) = 0) :
    NoGain d δ := by
  let J := (L.comp (variationMap δ)).comp oddMap
  have powers := powers_of_waves h J (d := d) tests
  refine ⟨reference_upper h, fun Q hQ => ?_⟩
  by_contra! fail
  have strict (θ : ℝ) : directionAt δ Q θ < 0 :=
    negative_on_circle h Q θ (fail _ (sphere h θ).1 (sphere h θ).2)
  have bad : J (correction δ Q false + correction δ Q true) < 0 := by
    exact neg _ fun θ => by
      rw [symmetrize]
      linarith only [strict θ, strict (π - θ), strict (θ + π), strict (-θ)]
  rw [map_add, correction_zero hd hQ J powers, correction_zero hd hQ J powers] at bad
  simp at bad

theorem tests_of_moments (hK : 0 < K) (hN : N ≤ K) (top : d ≤ 4 * N)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (one : L (fun _ => 1) = 1)
    (odd : ∀ k < N, L (fun x => cos ((4 * (k : ℝ) + 2) * x)) = oddMoment (angle K) k)
    (even : ∀ k < N, L (fun x => cos ((4 * (k : ℝ) + 4) * x)) = evenMoment (angle K) (k+1)) :
    ∀ j ≤ d, L (variationMap (angle K) (oddMap (values (wave (angle K) j)))) = 0 := by
  have h := angle_mem hK
  have lo (k : ℕ) (hk : k ≤ N) : L (low k) = evenMoment (angle K) k := by
    rcases k with _ | k
    · rw [show low 0 = fun _ => 1 by ext; simp [low], one, evenMoment]
    · rw [show low (k+1) = (fun x => cos ((4 * (k : ℝ) + 4) * x)) by
        ext x; unfold low; push_cast; ring_nf]
      exact even k hk
  have hi (k : ℕ) (hk : k < N) : L (high k) = oddMoment (angle K) k := odd k hk
  intro j hj
  have e : oddMap (values (wave (angle K) j)) =
      (1 - (-1 : ℝ) ^ j) • values (wave (angle K) j) := by
    ext x
    rw [odd_apply, wave_sign, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_smul, map_smul, smul_eq_mul]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow, sub_self, zero_mul]
  suffices hz : L (variationMap (angle K) (values (wave (angle K) j))) = 0 by
    rw [hz, mul_zero]
  have cases : (∃ k < N, j = 4 * k + 1) ∨ (∃ k < N, j = 4 * k + 3) := by
    obtain ⟨i, hi⟩ := ho
    by_cases rem : j % 4 = 1
    · exact Or.inl ⟨j / 4, by omega, by omega⟩
    · exact Or.inr ⟨j / 4, by omega, by omega⟩
  rcases cases with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [left_wave h, map_smul, map_add, map_smul, map_smul,
      hi k hk, lo k hk.le, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      (pair_recurrence (hk.trans_le hN)).1, mul_zero]
  · rw [right_wave h, map_smul, map_sub, map_smul, map_smul,
      hi k hk, lo (k+1) hk, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      (pair_recurrence (hk.trans_le hN)).2, mul_zero]

theorem no_gain_of_moments (hK : 0 < K) (hN : N ≤ K) (hd : 1 ≤ d) (top : d ≤ 4 * N)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (neg : ∀ f : ℝ → ℝ, (∀ θ, f θ < 0) → L f < 0)
    (one : L (fun _ => 1) = 1)
    (odd : ∀ k < N, L (fun x => cos ((4 * (k : ℝ) + 2) * x)) = oddMoment (angle K) k)
    (even : ∀ k < N, L (fun x => cos ((4 * (k : ℝ) + 4) * x)) = evenMoment (angle K) (k+1)) :
    NoGain d (angle K) :=
  no_gain_of_tests (angle_mem hK) hd L neg (tests_of_moments hK hN top L one odd even)

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
