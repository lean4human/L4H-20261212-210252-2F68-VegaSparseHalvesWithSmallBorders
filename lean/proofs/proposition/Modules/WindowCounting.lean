import CircularCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace AndrasfaiCircle

def earlier (S : Finset ℤ) (z : ℤ) : Finset ℤ :=
  S.filter (· < z)

theorem sum_double_prefix_add_one (S : Finset ℤ) :
    (∑ x ∈ S, (2 * ((earlier S x).card : ℝ) + 1)) = (S.card : ℝ)^2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have hnot : a ∉ S := fun ha => lt_irrefl a (hmax a ha)
    have ha : earlier (insert a S) a = S := by
      ext x
      by_cases hx : x ∈ S
      · simp [earlier, hx, hmax x hx]
      · simp [earlier, hx]
        exact fun heq => heq.ge
    have hprefix : ∀ x ∈ S, earlier (insert a S) x = earlier S x := by
      intro x hx
      unfold earlier
      rw [Finset.filter_insert, ite_eq_right (not_lt_of_gt (hmax x hx))]
    rw [Finset.sum_insert hnot, ha]
    have hsum :
        (∑ x ∈ S, (2 * ((earlier (insert a S) x).card : ℝ) + 1)) =
          ∑ x ∈ S, (2 * ((earlier S x).card : ℝ) + 1) := by
      exact Finset.sum_congr rfl (fun x hx => by rw [hprefix x hx])
    rw [hsum, ih, Finset.card_insert_of_notMem hnot, Nat.cast_succ]
    ring

def outgoing (S : Finset ℤ) (l x : ℤ) : Finset ℤ :=
  S.filter (fun y => x+l < y)

def shortForward (S : Finset ℤ) (l x : ℤ) : Finset ℤ :=
  S.filter (fun y => x ≤ y ∧ y ≤ x+l)

theorem count_prefix_short_outgoing (S : Finset ℤ) (l : ℤ) (hl : 0 ≤ l) (x : ℤ) :
    (earlier S x).card + (shortForward S l x).card + (outgoing S l x).card = S.card := by
  have hfilter : (S.filter (fun y => ¬ y < x)).filter (fun y => y ≤ x+l)
      = shortForward S l x := by
    ext y
    simp [shortForward, Finset.mem_filter, not_lt, and_assoc]
  have hrest : (S.filter (fun y => ¬ y < x)).filter (fun y => ¬ y ≤ x+l)
      = outgoing S l x := by
    ext y
    simp only [outgoing, Finset.mem_filter, not_lt, not_le]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, by omega⟩, h.2⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun y => ¬ y < x)) (fun y => y ≤ x+l)
  rw [hfilter, hrest] at h
  unfold earlier
  have h' := Finset.card_filter_add_card_filter_not (s := S) (fun y => y < x)
  omega

theorem window_edge_bound (S : Finset ℤ) (start finish l : ℤ)
    (hstart : ∀ x ∈ S, start ≤ x) :
    (∑ x ∈ earlier S (finish-l), (outgoing S l x).card) ≤
      (earlier S (finish-l)).card * (outgoing S l start).card := by
  calc
    (∑ x ∈ earlier S (finish-l), (outgoing S l x).card) ≤
        ∑ _x ∈ earlier S (finish-l), (outgoing S l start).card := by
      refine Finset.sum_le_sum (fun x hx => Finset.card_le_card ?_)
      intro y hy
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      obtain ⟨hyS, hly⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyS, by have := hstart x hxS; omega⟩
    _ = _ := by simp

theorem dense_window_negative_weight (t : ℝ) (S : Finset ℤ) (finish l : ℤ)
    (hl : 0 ≤ l) (hsize : (S.card : ℝ) = 5*t)
    (hedges : 2*t^2 < ∑ x ∈ earlier S (finish-l), ((outgoing S l x).card : ℝ)) :
    (∑ x ∈ earlier S (finish-l), (2*((shortForward S l x).card : ℝ)-1-6*t)) < 0 := by
  let left := earlier S (finish-l)
  have hprefix (x : ℤ) (hx : x ∈ left) : earlier S x = earlier left x := by
    have hx' := (Finset.mem_filter.mp hx).2
    ext y
    simp only [left, earlier, Finset.mem_filter]
    constructor
    · exact fun h => ⟨⟨h.1, lt_trans h.2 hx'⟩, h.2⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  have hlocal :
      (∑ x ∈ left, (2*((shortForward S l x).card : ℝ)-1-6*t)) =
        ∑ x ∈ left, (4*t - (2*((earlier left x).card : ℝ)+1) -
          2*((outgoing S l x).card : ℝ)) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hcount : ((earlier S x).card : ℝ) + ((shortForward S l x).card : ℝ) +
        ((outgoing S l x).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast count_prefix_short_outgoing S l hl x
    rw [hprefix x hx, hsize] at hcount
    linarith
  change (∑ x ∈ left, (2*((shortForward S l x).card : ℝ)-1-6*t)) < 0
  rw [hlocal]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_double_prefix_add_one,
    Finset.sum_const, nsmul_eq_mul]
  nlinarith [sq_nonneg ((left.card : ℝ) - 2*t)]


theorem exists_sparse_window (p : ℤ) (hp : 0 < p) (weight : ℤ → ℝ)
    (htotal : 0 ≤ periodSum p weight) (len : ℤ → ℕ) (t : ℝ) (l : ℤ)
    (hl : 0 ≤ l) (window : ℤ → Finset ℤ) (finish : ℤ → ℤ)
    (hsize : ∀ a ∈ Finset.Ico (0 : ℤ) p, ((window a).card : ℝ) = 5*t)
    (hweight : ∀ a ∈ Finset.Ico (0 : ℤ) p,
      (∑ i ∈ Finset.range (len a), weight ((a+(i : ℤ)) % p)) =
        ∑ x ∈ earlier (window a) (finish a-l),
          (2*((shortForward (window a) l x).card : ℝ)-1-6*t)) :
    ∃ a ∈ Finset.Ico (0 : ℤ) p,
      (∑ x ∈ earlier (window a) (finish a-l),
        ((outgoing (window a) l x).card : ℝ)) ≤ 2*t^2 := by
  obtain ⟨a, ha, hnonneg⟩ := exists_nonnegative_arc p hp weight htotal len
  refine ⟨a, ha, le_of_not_gt (fun hedge => ?_)⟩
  rw [hweight a ha] at hnonneg
  exact (not_lt_of_ge hnonneg)
    (dense_window_negative_weight t (window a) (finish a) l hl (hsize a ha) hedge)

end AndrasfaiCircle
