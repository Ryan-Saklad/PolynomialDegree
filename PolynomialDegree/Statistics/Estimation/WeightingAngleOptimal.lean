module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleOptimalStatement
public import PolynomialDegree.Statistics.Estimation.WeightingAngleUnique
public import PolynomialDegree.Statistics.Estimation.WeightingAngleDescent
public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitzAt
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-! # Strict optimality at every regular degree before the first negative pivot

A positive definite Toeplitz matrix allows an arbitrary observation
angle in the support. Under a bound on the sphere, the squared error
expansion forces exact agreement on all the associated observations.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Finset

variable {δ : ℝ} {n d : ℕ}

theorem optimal_before (h : δ ∈ Set.Ioo 0 (π / 4)) (hn : 0 < n)
    (hp : ∀ j < n, 0 < pivot δ j) : NoGain (2*n) δ := by
  obtain ⟨L, neg, moments⟩ := toeplitz_quadrature _ _ (moment_pd hp)
  exact no_gain_of_tests h (by omega) L neg (tests_of_modes h hp L moments)

theorem first_injective (h : δ ∈ Set.Ioo 0 (π / 4)) (d : ℕ) :
    Function.Injective (fun i : Fin (d+1) =>
      first δ (phase δ + (i : ℝ) / ((d : ℝ)+1) * π)) := by
  have mem (i : Fin (d+1)) : phase δ + (i : ℝ) / ((d : ℝ)+1) * π - phase δ ∈
      Set.Icc (0 : ℝ) π := by
    rw [add_sub_cancel_left]
    have b : (i : ℝ) < (d : ℝ) + 1 := by exact_mod_cast i.isLt
    exact ⟨by positivity, mul_le_of_le_one_left pi_pos.le ((div_lt_one (by positivity)).mpr b).le⟩
  intro i j eq
  have g := congrArg (fun x => x * cos (phase δ)) eq
  simp only [first_cos h] at g
  have e := injOn_cos (mem i) (mem j) g
  rw [add_sub_cancel_left, add_sub_cancel_left] at e
  apply Fin.ext
  exact_mod_cast (div_left_inj₀ (show ((d : ℝ) + 1) ≠ 0 by positivity)).mp
    (mul_right_cancel₀ pi_pos.ne' e)


theorem unique_before (h : δ ∈ Set.Ioo 0 (π / 4)) (hn : 0 < n)
    (hp : ∀ j < n, 0 < pivot δ j) : SphereUnique (2*n) δ := by
  intro Q hQ bound
  have hd : 1 ≤ 2 * n := by omega
  have good (θ : ℝ) : loss δ Q (population δ θ) ≤ (1 + tan δ)^2 :=
    bound _ (sphere h θ).1 (sphere h θ).2
  let F := variationMap δ (oddMap (correction δ Q false + correction δ Q true))
  have nonpos (θ : ℝ) : F θ ≤ 0 := by
    have e (x : ℝ) := (direction_nonpos h Q x (good x)).1
    unfold F
    rw [symmetrize]
    exact add_nonpos (add_nonpos (add_nonpos (e _) (e _)) (e _)) (e _)
  have vanish (θ : ℝ) : F θ = 0 := by
    obtain ⟨L, supp, moments⟩ := toeplitz_quadrature_at _ _ (moment_pd hp) θ
    let J := (L.comp (variationMap δ)).comp oddMap
    have powers := powers_of_waves h J (d := 2*n) (tests_of_modes h hp L moments)
    have mean : L F = 0 := by
      change J (correction δ Q false + correction δ Q true) = 0
      rw [map_add, correction_zero hd hQ J powers, correction_zero hd hQ J powers, add_zero]
    exact (nonpos θ).eq_or_lt.resolve_right (fun lt => (supp F nonpos lt).ne mean)
  have all (i : Bool) (x : ℝ) : answer Q i x = (1 + tan δ) * x := by
    refine answer_of_injective hd hQ i (first_injective h _) _ ?_ x
    intro j
    exact sub_eq_zero.mp (symmetrized_zero h Q good _ (vanish _) i).1
  funext i y
  let a : ↥(panel i) := ⟨site i, Finset.mem_singleton_self _⟩
  calc Q i y = answer Q i (y a) := by
        unfold answer
        congr 1
        funext j
        have he : j = a := Subtype.ext (Finset.mem_singleton.mp j.2)
        rw [he]
    _ = reference δ i y := all i (y a)


theorem reference_poly (δ : ℝ) (hd : 1 ≤ d) : polynomialRule (reference δ) d := by
  refine poly_of_values _ _ (fun i => ⟨Polynomial.C (1+tan δ) * Polynomial.X, ?_, ?_⟩)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using hd)
  · ext x
    simp [answer, reference, values]

theorem first_gain (h : δ ∈ Set.Ioo 0 (π / 4)) (hn : 0 < n)
    (hp : ∀ j < n, 0 < pivot δ j) (bad : pivot δ n < 0) :
    FirstGain (2*n) δ :=
  ⟨reference_poly δ (by omega), optimal_before h hn hp, unique_before h hn hp,
    first_negative_gain h hp bad⟩

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
