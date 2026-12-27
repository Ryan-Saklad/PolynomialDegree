module

public import PolynomialDegree.Statistics.Estimation.WeightingStatement
import Mathlib.Tactic

@[expose] public section

/-! # Compactness of coordinate-square preimages

If a set of nonnegative squared magnitudes is compact, then the corresponding
sign-symmetric coordinate class `squaresIn D` is compact.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation

variable {ι : Type*} [Fintype ι]

theorem isCompact_squaresIn {D : Set (ι → ℝ)} (hD : IsCompact D) :
    IsCompact (squaresIn D) := by
  obtain ⟨B, hB⟩ := hD.isBounded.exists_norm_le
  have box : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (-(B + 1)) (B + 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have cont : Continuous (fun x : ι → ℝ => fun i => x i ^ 2) := by fun_prop
  refine box.of_isClosed_subset (hD.isClosed.preimage cont) ?_
  intro x hx i _
  have bound : x i ^ 2 ≤ B :=
    (le_abs_self (x i ^ 2)).trans ((norm_le_pi_norm (fun j => x j ^ 2) i).trans
      (hB _ hx))
  constructor <;> nlinarith [sq_nonneg (x i + 1 / 2), sq_nonneg (x i - 1 / 2)]

end PolynomialDegree.Statistics.Estimation
