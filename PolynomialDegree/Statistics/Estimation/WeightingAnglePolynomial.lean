module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleWaves

@[expose] public section

/-! # Eliminating monomials by the Chebyshev recurrence

A linear functional killing the first Chebyshev polynomials also
kills all monomials through the same degree. The proof uses the
three-term recurrence, including the endpoint identities.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Polynomial Polynomial.Chebyshev

variable {δ : ℝ}

def monomialWave (δ : ℝ) (i j : ℕ) (x : ℝ) := x ^ i * values (wave δ j) x

theorem end_recurrence (δ : ℝ) (i : ℕ) :
    cos (phase δ) • monomialWave δ (i+1) 0 = monomialWave δ i 1 := by
  ext x
  simp [monomialWave, wave_value, pow_succ]
  ring

theorem three_term (δ : ℝ) (i j : ℕ) :
    (2 * cos (phase δ)) • monomialWave δ (i+1) (j+1) =
      monomialWave δ i (j+2) + monomialWave δ i j := by
  ext x
  simp only [monomialWave, Pi.smul_apply, Pi.add_apply, smul_eq_mul, wave_value,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, T_add_two, eval_sub, eval_mul,
    eval_X, eval_ofNat, pow_succ]
  ring

theorem powers_of_waves (h : δ ∈ Set.Ioo 0 (π / 4)) (J : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    {d : ℕ} (tests : ∀ j ≤ d, J (values (wave δ j)) = 0) :
    ∀ n ≤ d, J (fun x => x ^ n) = 0 := by
  have core (i j : ℕ) (ij : i + j ≤ d) : J (monomialWave δ i j) = 0 := by
    induction i generalizing j with
    | zero =>
      have eq : monomialWave δ 0 j = values (wave δ j) := by ext; simp [monomialWave]
      rw [eq]
      exact tests j (by omega)
    | succ i ih =>
      rcases j with _ | j
      · have eq := congrArg (fun f => J f) (end_recurrence δ i)
        rw [map_smul, smul_eq_mul, ih 1 (by omega)] at eq
        exact (mul_eq_zero.mp eq).resolve_left (phase_cos h).ne'
      · have eq := congrArg (fun f => J f) (three_term δ i j)
        rw [map_smul, smul_eq_mul, map_add, ih (j+2) (by omega), ih j (by omega),
          zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left
          (mul_ne_zero two_ne_zero (phase_cos h).ne')
  intro n hn
  have eq : monomialWave δ n 0 = fun x => x ^ n := by
    ext x
    simp [monomialWave, wave_value]
  rw [← eq]
  exact core n 0 (by omega)

theorem poly_of_values (Q : Rule) (d : ℕ)
    (P : ∀ i, ∃ p : ℝ[X], p.natDegree ≤ d ∧ answer Q i = values p) :
    polynomialRule Q d := by
  intro i
  obtain ⟨p, hp, eval⟩ := P i
  refine ⟨fun j => p.coeff j, fun x => ?_⟩
  rw [eval, values, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Finset.sum_range]

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
