import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace AndrasfaiCircle

noncomputable def periodSum (p : ℤ) (weight : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range p.toNat, weight i

noncomputable def primitive (p : ℤ) (weight : ℤ → ℝ) (a : ℤ) : ℝ :=
  ((a / p : ℤ) : ℝ) * periodSum p weight +
    ∑ i ∈ Finset.range (a % p).toNat, weight i

theorem primitive_succ (p : ℤ) (hp : 0 < p) (weight : ℤ → ℝ) (a : ℤ) :
    primitive p weight (a + 1) = primitive p weight a + weight (a % p) := by
  let r := a % p
  let q := a / p
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hp
  have hdecomp : a + 1 = (r + 1) + p*q := by
    have h := Int.emod_add_mul_ediv a p
    change r + p*q = a at h
    omega
  have hmod : (a + 1) % p = (r+1) % p := by
    rw [hdecomp, Int.add_mul_emod_self_left]
  have hdiv : (a + 1) / p = (r+1) / p + q := by
    rw [hdecomp, Int.add_mul_ediv_left _ _ hp.ne']
  change primitive p weight (a + 1) =
    (q : ℝ) * periodSum p weight + (∑ i ∈ Finset.range r.toNat, weight i) + weight r
  unfold primitive
  rw [hmod, hdiv]
  have hnat : (r+1).toNat = r.toNat + 1 := by omega
  have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr₀
  by_cases h : r + 1 < p
  · rw [Int.ediv_eq_zero_of_lt (by omega) h, Int.emod_eq_of_lt (by omega) h,
      hnat, Finset.sum_range_succ, hcast, zero_add]
    ring
  · have hboundary : r + 1 = p := by omega
    have hpnat : p.toNat = r.toNat + 1 := by omega
    rw [hboundary, Int.ediv_self hp.ne', Int.emod_self, Int.toNat_zero,
      Finset.range_zero, Finset.sum_empty, add_zero]
    unfold periodSum
    rw [hpnat, Finset.sum_range_succ, hcast]
    push_cast
    ring

theorem arc_sum_eq_primitive_diff (p : ℤ) (hp : 0 < p) (weight : ℤ → ℝ)
    (a : ℤ) (len : ℕ) :
    (∑ i ∈ Finset.range len, weight ((a + (i : ℤ)) % p)) =
      primitive p weight (a + len) - primitive p weight a := by
  induction len with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    rw [← add_assoc, primitive_succ p hp]
    ring

theorem exists_nonnegative_arc (p : ℤ) (hp : 0 < p) (weight : ℤ → ℝ)
    (htotal : 0 ≤ periodSum p weight) (len : ℤ → ℕ) :
    ∃ a ∈ Finset.Ico (0 : ℤ) p,
      0 ≤ ∑ i ∈ Finset.range (len a), weight ((a + (i : ℤ)) % p) := by
  let s := Finset.Ico (0 : ℤ) p
  have hs : s.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hp⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s (primitive p weight) hs
  refine ⟨a, ha, ?_⟩
  rw [arc_sum_eq_primitive_diff p hp]
  let b : ℤ := a + (len a : ℤ)
  have ha₀ : 0 ≤ a := (Finset.mem_Ico.mp ha).1
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hmod : b % p ∈ s :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have h₀ : 0 ≤ b % p := (Finset.mem_Ico.mp hmod).1
  have hlt : b % p < p := (Finset.mem_Ico.mp hmod).2
  have hstep : primitive p weight (b % p) ≤ primitive p weight b := by
    unfold primitive
    rw [Int.ediv_eq_zero_of_lt h₀ hlt, Int.emod_eq_of_lt h₀ hlt]
    simp only [Int.cast_zero, zero_mul, zero_add]
    have h : 0 ≤ ((b / p : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg hb hp.le
    linarith only [mul_nonneg h htotal]
  exact sub_nonneg.mpr ((hmin _ hmod).trans hstep)

theorem sum_odd_range (s : ℕ) :
    (∑ i ∈ Finset.range s, (2 * (i : ℝ) + 1)) = (s : ℝ)^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem dense_half_negative_prefix (t : ℝ) (s : ℕ) (forward edges : ℕ → ℝ)
    (hcount : ∀ i ∈ Finset.range s, forward i + edges i = 5*t - i)
    (hedges : 2*t^2 < ∑ i ∈ Finset.range s, edges i) :
    (∑ i ∈ Finset.range s, (2*forward i - 1 - 6*t)) < 0 := by
  have hlocal :
      (∑ i ∈ Finset.range s, (2*forward i - 1 - 6*t)) =
        ∑ i ∈ Finset.range s, (4*t - (2 * (i : ℝ) + 1) - 2*edges i) := by
    apply Finset.sum_congr rfl
    intro i hi
    linarith [hcount i hi]
  rw [hlocal]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_odd_range,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [sq_nonneg ((s : ℝ) - 2*t)]

theorem dense_halves_large_arc_impossible (t a x y e₁ e₂ : ℝ)
    (ht : 0 ≤ t) (ha : 4*t ≤ a) (hb : a ≤ 5*t) (hdisjoint : x+y ≤ a)
    (he₁ : 2*t^2 < e₁) (he₂ : 2*t^2 < e₂)
    (hbound₁ : e₁ ≤ x*(5*t-a)) (hbound₂ : e₂ ≤ y*(5*t-a)) :
    False := by
  have hmul := mul_le_mul_of_nonneg_right hdisjoint (sub_nonneg.mpr hb)
  have hquad := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a-t by linarith)
  nlinarith only [hmul, hquad, he₁, he₂, hbound₁, hbound₂]

end AndrasfaiCircle
