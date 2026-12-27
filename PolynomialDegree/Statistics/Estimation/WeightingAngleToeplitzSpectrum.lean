module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitzShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

@[expose] public section

/-! # Real spectral representation of an orthogonal orbit

Apply the finite-dimensional spectral theorem to the sum of an orthogonal
operator and its inverse. On every eigenspace the symmetrized powers satisfy
the cosine recurrence. This is a real version of the usual unitary spectral
argument for trigonometric moments.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Finset Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma orbit_step (U : E ≃ₗᵢ[ℝ] E) {e : E} {t : ℝ}
    (h : U e + U.symm e = t • e) (k : ℕ) :
    (U ^ (k + 2)) e + (U ^ k) e = t • (U ^ (k + 1)) e := by
  have hi : (U ^ (k + 1)) (U.symm e) = (U ^ k) e := by
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, U.apply_symm_apply]
  rw [← map_smul, ← h, map_add, hi, pow_succ U (k + 1)]
  rfl

private lemma cosine_step (a : ℝ) (k : ℕ) :
    2 * cos (((k + 2 : ℕ) : ℝ) * a) + 2 * cos ((k : ℝ) * a) =
      (2 * cos a) * (2 * cos (((k + 1 : ℕ) : ℝ) * a)) := by
  rw [show ((k + 2 : ℕ) : ℝ) * a = ((k + 1 : ℕ) : ℝ) * a + a by push_cast; ring,
    show (k : ℝ) * a = ((k + 1 : ℕ) : ℝ) * a - a by push_cast; ring,
    cos_add, cos_sub]
  ring

/-- On an eigenspace of `U + U⁻¹`, the sum of opposite powers acts by
the corresponding doubled cosine. -/
theorem orthogonal_power_cos (U : E ≃ₗᵢ[ℝ] E) {e : E} {a : ℝ}
    (h : U e + U.symm e = (2 * cos a) • e) (k : ℕ) :
    (U ^ k) e + (U.symm ^ k) e = (2 * cos (k * a)) • e := by
  induction k using Nat.twoStepInduction with
  | zero => simp [two_smul]
  | one => simpa using h
  | more k ih₀ ih₁ =>
    have hr : U.symm e + U.symm.symm e = (2 * cos a) • e := by
      rw [LinearIsometryEquiv.symm_symm, add_comm, h]
    apply add_right_cancel (b := (U ^ k) e + (U.symm ^ k) e)
    rw [add_add_add_comm, orbit_step U h, orbit_step U.symm hr, ← smul_add, ih₁, ih₀,
      smul_smul, ← add_smul, cosine_step]

private lemma orthogonal_cosine_mode (U : E ≃ₗᵢ[ℝ] E) {e : E} {a : ℝ}
    (h : U e + U.symm e = (2 * cos a) • e) (z : E) (k : ℕ) :
    ⟪e, (U ^ k) z + (U.symm ^ k) z⟫ = (2 * cos (k * a)) * ⟪e, z⟫ := by
  have hs : (U ^ k).symm = U.symm ^ k := by
    change (U ^ k)⁻¹ = U⁻¹ ^ k
    exact (inv_pow U k).symm
  have ht : (U.symm ^ k).symm = U ^ k := by rw [← hs, LinearIsometryEquiv.symm_symm]
  rw [inner_add_right, ← ht, ← (U.symm ^ k).inner_map_eq_flip]
  rw [← hs, ← (U ^ k).inner_map_eq_flip, hs, add_comm, ← inner_add_left,
    orthogonal_power_cos U h, real_inner_smul_left]

/-- Every real orthogonal orbit in dimension `m` has a nonnegative cosine
representation at all powers, using at most `m` angles in `[0, π/2]`. -/
theorem orthogonal_cosine_atoms [FiniteDimensional ℝ E] {m : ℕ}
    (hd : Module.finrank ℝ E = m) (U : E ≃ₗᵢ[ℝ] E) (z : E) :
    ∃ w θ : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, θ i ∈ Set.Icc 0 (π / 2)) ∧
      ∀ k : ℕ, (∑ i, w i * cos (2 * (k : ℝ) * θ i)) = ⟪z, (U ^ k) z⟫ := by
  let T : E →ₗ[ℝ] E := U.toLinearEquiv.toLinearMap + U.symm.toLinearEquiv.toLinearMap
  have ht : T.IsSymmetric := by
    intro x y
    change ⟪U x + U.symm x, y⟫ = ⟪x, U y + U.symm y⟫
    rw [inner_add_left, inner_add_right, U.inner_map_eq_flip, U.symm.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm, add_comm]
  let b := ht.eigenvectorBasis hd
  let t := ht.eigenvalues hd
  let a (i : Fin m) := arccos (t i / 2)
  have he (i : Fin m) : U (b i) + U.symm (b i) = (2 * cos (a i)) • b i := by
    have hi : U (b i) + U.symm (b i) = t i • b i := ht.apply_eigenvectorBasis hd i
    have hb : |t i| ≤ 2 := by
      have h := norm_add_le (U (b i)) (U.symm (b i))
      rw [hi, norm_smul, Real.norm_eq_abs, U.norm_map, U.symm.norm_map,
        b.orthonormal.norm_eq_one, mul_one] at h
      linarith
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    rw [hi, show 2 * cos (a i) = t i by
      unfold a
      rw [cos_arccos (by linarith) (by linarith)]
      ring]
  refine ⟨fun i => ⟪b i, z⟫ ^ 2, fun i => a i / 2, fun _ => sq_nonneg _, ?_, ?_⟩
  · exact fun i => ⟨div_nonneg (arccos_nonneg _) (by norm_num),
      div_le_div_of_nonneg_right (arccos_le_pi _) (by norm_num)⟩
  intro k
  have hs : (U ^ k).symm = U.symm ^ k := by
    change (U ^ k)⁻¹ = U⁻¹ ^ k
    exact (inv_pow U k).symm
  have hh := b.sum_inner_mul_inner z ((U ^ k) z + (U.symm ^ k) z)
  have hr : ⟪z, (U ^ k) z + (U.symm ^ k) z⟫ = 2 * ⟪z, (U ^ k) z⟫ := by
    rw [inner_add_right, ← hs, ← (U ^ k).inner_map_eq_flip, real_inner_comm z, two_mul]
  rw [hr] at hh
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [← hh, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [orthogonal_cosine_mode U (he i), real_inner_comm (b i) z,
    show 2 * (k : ℝ) * (a i / 2) = k * a i by ring]
  ring

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

