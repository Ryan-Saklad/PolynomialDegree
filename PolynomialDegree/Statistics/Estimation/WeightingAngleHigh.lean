module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleGain
public import PolynomialDegree.Statistics.Estimation.WeightingAngleLow
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # From a negative first variation to uniform improvement

The perturbation found by eliminating the highest mode gives a
uniformly smaller squared risk on the entire ball after a sufficiently
small common step.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

open Polynomial

variable {δ : ℝ} {d K : ℕ}

def move (δ : ℝ) (p : ℝ[X]) (a : ℝ) : Rule :=
  fun i y =>
    let v := y ⟨site i, Finset.mem_singleton_self _⟩
    (1 + tan δ) * v + a * values p v

theorem move_poly (p : ℝ[X]) (a : ℝ) (hd : 1 ≤ d) (hp : p.natDegree ≤ d) :
    polynomialRule (move δ p a) d := by
  refine poly_of_values _ _ fun i => ⟨C (1 + tan δ) * X + C a * p, ?_, ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simpa using hd))
      ((natDegree_C_mul_le _ _).trans hp))
  · ext x
    simp [answer, move, values]

def stepRate (δ : ℝ) (p : ℝ[X]) (a : ℝ) (x : Fin 3 → ℝ) :=
  (1 + tan δ) * ((contrast x - coordinate δ x) * values p (x 0) +
    (-contrast x - coordinate δ x) * values p (x 1)) +
    a * (values p (x 0) ^ 2 + values p (x 1) ^ 2) / 2

theorem loss_move (h : δ ∈ Set.Ioo 0 (π / 4)) (p : ℝ[X]) (a : ℝ) (x : Fin 3 → ℝ) :
    loss δ (move δ p a) x = loss δ (reference δ) x + a * stepRate δ p a x := by
  rw [expansion h]
  have e (i : Bool) (v : ℝ) : correction δ (move δ p a) i v = a * values p v := by
    simp [correction, move, answer]
  rw [e, e]
  unfold stepRate
  ring

theorem stepRate_circle (h : δ ∈ Set.Ioo 0 (π / 4)) (p : ℝ[X]) (θ : ℝ) :
    stepRate δ p 0 (population δ θ) =
      2 * (1 + tan δ) * variationMap δ (values p) θ := by
  rw [stepRate, coordinate_population h, contrast_population, variation_apply]
  simp [population]
  ring

theorem reference_continuous (h : δ ∈ Set.Ioo 0 (π / 4)) :
    Continuous (loss δ (reference δ)) := by
  have eq : loss δ (reference δ) =
      fun x => (1 + tan δ) ^ 2 * (contrast x ^ 2 + coordinate δ x ^ 2) :=
    funext (reference_loss h)
  rw [eq]
  unfold contrast coordinate middle
  fun_prop

theorem rate_continuous (δ : ℝ) (p : ℝ[X]) :
    Continuous (fun z : ℝ × (Fin 3 → ℝ) => stepRate δ p z.1 z.2) := by
  have eval : Continuous (values p) := p.continuous
  unfold stepRate contrast coordinate middle
  fun_prop

theorem gain_of_descent (h : δ ∈ Set.Ioo 0 (π / 4)) (hd : 1 ≤ d)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) (desc : ∀ θ, variationMap δ (values p) θ < 0) :
    Gain d δ := by
  have neg (x : Fin 3 → ℝ) (hx : x ∈ squaresIn domain)
      (eq : loss δ (reference δ) x = (1 + tan δ) ^ 2) :
      stepRate δ p 0 x < 0 := by
    obtain ⟨θ, rfl⟩ := active h x hx eq
    rw [stepRate_circle h]
    have ct := tan_positive h
    exact mul_neg_of_pos_of_neg (by positivity) (desc θ)
  have compact := isCompact_squaresIn compact_domain
  obtain ⟨a, _, bound⟩ := uniform_descent compact _ _ _
    (reference_continuous h) (rate_continuous δ p) (reference_upper h) neg
  have ne : (squaresIn domain).Nonempty := ⟨_, (sphere h 0).1⟩
  have cont : Continuous (loss δ (move δ p a)) := by
    have eq : loss δ (move δ p a) = fun x =>
        loss δ (reference δ) x + a * stepRate δ p a x := funext (loss_move h p a)
    rw [eq]
    exact (reference_continuous h).add (continuous_const.mul
      ((rate_continuous δ p).comp (continuous_const.prodMk continuous_id)))
  obtain ⟨x, hx, top⟩ := compact.exists_isMaxOn ne cont.continuousOn
  refine ⟨move δ p a, loss δ (move δ p a) x, move_poly p a hd hp,
    fun _ => rfl, ?_, fun _ hy => top hy⟩
  rw [loss_move h]
  exact bound x hx

theorem resonance_gain (K : ℕ) (hK : 0 < K) : Gain (4 * K + 1) (angle K) := by
  obtain ⟨p, hp, e⟩ := constant_direction hK
  exact gain_of_descent (angle_mem hK) (by omega) p hp fun θ => by rw [e]; norm_num

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
