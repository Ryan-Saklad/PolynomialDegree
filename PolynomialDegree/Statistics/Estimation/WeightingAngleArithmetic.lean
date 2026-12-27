module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleException

@[expose] public section

/-! # Location and sign of the first nonpositive pivot

Write π/(4δ) as an odd positive integer h plus r in [0,2).
For r positive, let m be the first integer for which m r reaches one.
With k = q h + d, reducing twice the phase times k modulo π leaves
dπ/2 − 2(d−q r)δ. The parity of d selects a pair of cosines or
a pair of sines and gives the exact index m h + 1.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real

variable {δ r : ℝ} {h m : ℕ}

/-- Partition the angle range by the odd integer below π/(4δ)
and, for positive remainder, the first multiple of the remainder
that reaches one. -/
theorem pivot_cases (hd : δ ∈ Set.Ioo 0 (π / 4)) :
    (∃ h : ℕ, Odd h ∧ δ = π / (4 * (h : ℝ))) ∨
    ∃ (h m : ℕ) (r : ℝ), Odd h ∧ r ∈ Set.Ioo 0 2 ∧ π / (4 * δ) = h + r ∧
      0 < m ∧ ((m : ℝ) - 1) * r < 1 ∧ 1 ≤ (m : ℝ) * r := by
  let T := π / (4 * δ)
  have pp : 0 < 4 * δ := by linarith [hd.1]
  have lo : 1 < T := (lt_div_iff₀ pp).mpr (by linarith [hd.2])
  let n := ⌊(T - 1) / 2⌋₊
  let h := 2 * n + 1
  have odd : Odd h := ⟨n, rfl⟩
  let r := T - (h : ℝ)
  have low : 0 ≤ r := by
    unfold r h n
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (T - 1) / 2 by linarith)]
  have high : r < 2 := by
    unfold r h n
    push_cast
    linarith [Nat.lt_floor_add_one ((T - 1) / 2)]
  rcases low.eq_or_lt with hz | hr
  · left
    refine ⟨h, odd, ?_⟩
    have hh : π / (4 * δ) = (h : ℝ) := sub_eq_zero.mp hz.symm
    have pos : 0 < (h : ℝ) := by rw [← hh]; exact zero_lt_one.trans lo
    apply (eq_div_iff (show 4 * (h : ℝ) ≠ 0 by positivity)).mpr
    linarith [(div_eq_iff pp.ne').mp hh]
  right
  have p : 0 < 1 / r := one_div_pos.mpr hr
  refine ⟨h, ⌈1 / r⌉₊, r, odd, ⟨hr, high⟩, ?_, Nat.ceil_pos.mpr p, ?_, ?_⟩
  · change T = (h : ℝ) + r
    unfold r
    ring
  · exact (lt_div_iff₀ hr).mp (by linarith [Nat.ceil_lt_add_one p.le])
  · exact (div_le_iff₀ hr).mp (Nat.le_ceil _)

private theorem phase_block (hh : Odd h) (ht : π / (4 * δ) = h + r) (hd : 0 < δ)
    (q d : ℕ) :
    ∃ n : ℕ, 2 * ((q * h + d : ℕ) : ℝ) * phase δ =
      ((d : ℝ) * π / 2 - 2 * ((d : ℝ) - q * r) * δ) + (n : ℝ) * π := by
  obtain ⟨a, rfl⟩ := hh
  refine ⟨q * a, ?_⟩
  have ht' := (div_eq_iff (show 4 * δ ≠ 0 by positivity)).mp ht
  unfold phase
  push_cast at ht' ⊢
  linear_combination (q : ℝ) / 2 * ht'

private theorem even_block {k n : ℕ} {x : ℝ}
    (e : 2 * (k : ℝ) * phase δ = -(2 * x * δ) + (n : ℝ) * π) :
    sin (2 * ((k : ℝ) + 1) * phase δ) * cos (2 * (k : ℝ) * phase δ) =
    cos (2 * (x + 1) * δ) * cos (2 * x * δ) := by
  have e' : 2 * ((k : ℝ) + 1) * phase δ =
      π / 2 - 2 * (x + 1) * δ + (n : ℝ) * π := by
    unfold phase at e ⊢
    linarith
  rw [e', e, sin_add_nat_mul_pi, cos_add_nat_mul_pi, sin_pi_div_two_sub, cos_neg,
    mul_mul_mul_comm, ← sq, ← pow_mul, mul_comm n 2, pow_mul]
  simp

private theorem odd_block {k n : ℕ} {x : ℝ}
    (e : 2 * (k : ℝ) * phase δ = π / 2 - 2 * x * δ + (n : ℝ) * π) :
    sin (2 * ((k : ℝ) + 1) * phase δ) * cos (2 * (k : ℝ) * phase δ) =
      sin (2 * (x + 1) * δ) * sin (2 * x * δ) ∧
    (x = 0 → cos (2 * (k : ℝ) * phase δ) = 0) := by
  have e' : 2 * ((k : ℝ) + 1) * phase δ =
      π - 2 * (x + 1) * δ + (n : ℝ) * π := by
    unfold phase at e ⊢
    linarith
  rw [e', e, sin_add_nat_mul_pi, cos_add_nat_mul_pi, sin_pi_sub, cos_pi_div_two_sub,
    mul_mul_mul_comm, ← sq, ← pow_mul, mul_comm n 2, pow_mul]
  simp
  rintro rfl
  simp

private theorem small_argument (hd : 0 < δ) (ht : π / (4 * δ) = h + r) {x : ℝ}
    (lt : x < h + r) : 2 * x * δ < π / 2 := by
  rw [← ht] at lt
  linarith [(lt_div_iff₀ (show 0 < 4 * δ by positivity)).mp lt]

private theorem positive_block (hd : 0 < δ) (hh : Odd h) (hr : 0 < r)
    (ht : π / (4 * δ) = h + r) (hfirst : ((m : ℝ) - 1) * r < 1)
    (q d : ℕ) (hdh : d < h) (le : q * h + d ≤ m * h) :
    0 < sin (2 * (((q * h + d : ℕ) : ℝ) + 1) * phase δ) *
      cos (2 * ((q * h + d : ℕ) : ℝ) * phase δ) := by
  let x := (d : ℝ) - q * r
  have hp : 0 < h := by omega
  have hp' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp
  have qle : q ≤ m := Nat.le_of_mul_le_mul_right (by omega) hp
  have upper : x + 1 < h + r := by
    have d' : (d : ℝ) + 1 ≤ h := by exact_mod_cast hdh
    have t : 0 ≤ (q : ℝ) * r := by positivity
    unfold x
    linarith
  have lower : -x < h + r := by
    have qle' : (q : ℝ) ≤ m := by exact_mod_cast qle
    unfold x
    linarith [mul_le_mul_of_nonneg_right qle' hr.le, Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨n, e⟩ := phase_block hh ht hd q d
  change 2 * ((q * h + d : ℕ) : ℝ) * phase δ =
    ((d : ℝ) * π / 2 - 2 * x * δ) + (n : ℝ) * π at e
  have top := small_argument hd ht upper
  have rise : 2 * x * δ < 2 * (x + 1) * δ := by linarith
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨i, hi⟩ := he
    have hi' : (d : ℝ) = i + (i : ℝ) := by exact_mod_cast hi
    have angle : 2 * ((q * h + d : ℕ) : ℝ) * phase δ =
        -(2 * x * δ) + ((i + n : ℕ) : ℝ) * π := by
      rw [e, hi']
      push_cast
      ring
    rw [even_block angle]
    have bot := small_argument hd ht lower
    exact mul_pos (cos_pos_of_mem_Ioo ⟨by linarith, top⟩)
      (cos_pos_of_mem_Ioo ⟨by linarith, rise.trans top⟩)
  · obtain ⟨i, hi⟩ := ho
    have hi' : (d : ℝ) = 2 * (i : ℝ) + 1 := by exact_mod_cast hi
    have angle : 2 * ((q * h + d : ℕ) : ℝ) * phase δ =
        π / 2 - 2 * x * δ + ((i + n : ℕ) : ℝ) * π := by
      rw [e, hi']
      push_cast
      ring
    rw [(odd_block angle).1]
    have qlt : q < m := lt_of_le_of_ne qle (by rintro rfl; omega)
    have qlt' : (q : ℝ) + 1 ≤ m := by exact_mod_cast qlt
    have pos : 0 < x := by
      have d' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have lt : (q : ℝ) * r ≤ ((m : ℝ) - 1) * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr.le
      unfold x
      linarith
    exact mul_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
      (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))

/-- The first nonpositive pivot after writing π/(4δ) = h+r with h
odd is at the zero-based index m h + 1. It vanishes exactly when
the first multiple of r reaching one hits one exactly. -/
theorem pivot_arithmetic (hd : δ ∈ Set.Ioo 0 (π / 4)) (hh : Odd h) (hr : r ∈ Set.Ioo 0 2)
    (ht : π / (4 * δ) = h + r) (hm : 0 < m)
    (hfirst : ((m : ℝ) - 1) * r < 1) (hlast : 1 ≤ (m : ℝ) * r) :
    (∀ k : ℕ, k < m * h + 1 →
      0 < sin (2 * ((k : ℝ) + 1) * phase δ) * cos (2 * (k : ℝ) * phase δ)) ∧
    ((m : ℝ) * r = 1 → cos (2 * ((m * h + 1 : ℕ) : ℝ) * phase δ) = 0) ∧
    (1 < (m : ℝ) * r → sin (2 * (((m * h + 1 : ℕ) : ℝ) + 1) * phase δ) *
      cos (2 * ((m * h + 1 : ℕ) : ℝ) * phase δ) < 0) := by
  have hp : 0 < h := by obtain ⟨a, ha⟩ := hh; omega
  constructor
  · intro k hk
    have eq : k / h * h + k % h = k := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have e := positive_block hd.1 hh hr.1 ht hfirst (k / h) (k % h)
      (Nat.mod_lt k hp) (by omega)
    rwa [eq] at e
  have bound : (m : ℝ) * r < 2 := by
    by_cases one : m = 1
    · simpa [one] using hr.2
    have ml : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have low : 1 * r ≤ ((m : ℝ) - 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.1.le
    linarith
  let x := 1 - (m : ℝ) * r
  obtain ⟨n, e⟩ := phase_block hh ht hd.1 m 1
  have angle : 2 * ((m * h + 1 : ℕ) : ℝ) * phase δ =
      π / 2 - 2 * x * δ + (n : ℝ) * π := by
    simpa [x] using e
  obtain ⟨prod, zero⟩ := odd_block angle
  refine ⟨fun eq => zero (sub_eq_zero.mpr eq.symm), fun gt => ?_⟩
  rw [prod]
  have left : 0 < 2 * (x + 1) * δ := by
    have : 0 < x + 1 := by unfold x; linarith
    have := hd.1
    positivity
  have up : 2 * (x + 1) * δ < π := by
    have le := mul_le_mul_of_nonneg_right (show x + 1 ≤ 1 by unfold x; linarith only [hlast]) hd.1.le
    linarith [hd.2, pi_pos]
  have bot : 0 < -(2 * x * δ) := by
    have lt : x < 0 := by unfold x; linarith
    linarith [mul_neg_of_neg_of_pos lt hd.1]
  have top : -(2 * x * δ) < π := by linarith [hd.2, pi_pos]
  have neg := sin_pos_of_pos_of_lt_pi bot top
  rw [sin_neg] at neg
  exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi left up) (by linarith)

/-- A reciprocal positive remainder gives a path terminating at a
vanishing cosine. -/
theorem pivot_reciprocal (hd : δ ∈ Set.Ioo 0 (π / 4)) (hh : Odd h) (hm : 0 < m)
    (ht : π / (4 * δ) = h + 1 / (m : ℝ)) :
    (∀ k : ℕ, k < m * h + 1 →
      0 < sin (2 * ((k : ℝ) + 1) * phase δ) * cos (2 * (k : ℝ) * phase δ)) ∧
    cos (2 * ((m * h + 1 : ℕ) : ℝ) * phase δ) = 0 := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have le : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have eq : (m : ℝ) * (1 / m) = 1 := by field_simp
  have p := one_div_pos.mpr pos
  have lt : (1 : ℝ) / m < 2 := (div_lt_iff₀ pos).mpr (by linarith)
  have first : ((m : ℝ) - 1) * (1 / m) < 1 := by linarith
  obtain ⟨a, b, _⟩ := pivot_arithmetic hd hh ⟨p, lt⟩ ht hm first eq.ge
  exact ⟨a, b eq⟩

/-- If π/(4δ) is an odd integer plus a positive reciprocal integer,
the weighting is minimax among all estimation procedures. -/
theorem linear_optimal_reciprocal (hd : δ ∈ Set.Ioo 0 (π / 4)) (hh : Odd h) (hm : 0 < m)
    (ht : π / (4 * δ) = h + 1 / (m : ℝ)) : LinearOptimal δ := by
  obtain ⟨a, b⟩ := pivot_reciprocal hd hh hm ht
  exact linear_optimal_closed hd (Nat.succ_pos _) a b

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
