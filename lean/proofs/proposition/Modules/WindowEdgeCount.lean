import WindowCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

open scoped BigOperators

namespace AndrasfaiCircle

theorem induced_edge_count_eq_outgoing (S : Finset ℤ) (l finish : ℤ) (hl : 0 ≤ l)
    (hfinish : ∀ x ∈ S, x ≤ finish)
    (G : SimpleGraph S) [DecidableRel G.Adj]
    (hAdj : ∀ u v : S, G.Adj u v ↔ l < |v.val-u.val|) :
    G.edgeSet.ncard = ∑ x ∈ earlier S (finish-l), (outgoing S l x).card := by
  have hsum (x : ℤ) :
      (outgoing S l x).card = ∑ y ∈ S, if x+l < y then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [outgoing]
  have hdeg (u : S) :
      G.degree u = ∑ v : S, if G.Adj u v then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [SimpleGraph.degree, G.neighborFinset_eq_filter]
  have hsplit (u v : S) :
      (if G.Adj u v then (1 : ℕ) else 0) =
        (if u.val+l < v.val then 1 else 0) + (if v.val+l < u.val then 1 else 0) := by
    have hadj : G.Adj u v ↔ u.val+l < v.val ∨ v.val+l < u.val := by
      rw [hAdj, lt_abs]
      omega
    by_cases h : u.val+l < v.val <;> by_cases h' : v.val+l < u.val
    · omega
    · simp [hadj.mpr (Or.inl h), h, h']
    · simp [hadj.mpr (Or.inr h'), h, h']
    · simp [(show ¬ G.Adj u v from fun e => (hadj.mp e).elim h h'), h, h']

  let f : ℤ → ℤ → ℕ := fun u v => if u+l < v then 1 else 0
  have hrepeat :
      (∑ u : S, ∑ v : S, (f u.val v.val + f v.val u.val)) =
        2 * ∑ x ∈ S, (outgoing S l x).card := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun (x y : S) => f y.val x.val)]
    rw [Finset.sum_coe_sort S (fun u => ∑ v : S, f u v.val)]
    have hlocal : (∑ u ∈ S, ∑ v : S, f u v.val) =
        ∑ u ∈ S, (outgoing S l u).card := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_coe_sort S (f u), hsum]
    rw [hlocal, two_mul]
  have hdouble := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, hsplit] at hdouble
  change (∑ u : S, ∑ v : S, (f u.val v.val + f v.val u.val)) =
    2 * G.edgeFinset.card at hdouble
  rw [hrepeat] at hdouble
  have hcanon : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcanon]
  have heq : G.edgeFinset.card = ∑ x ∈ S, (outgoing S l x).card := by omega
  rw [heq, earlier, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x < finish-l
  · simp [hx]
  · have hempty : outgoing S l x = ∅ := by
      ext y
      simp only [outgoing, Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun ⟨hy, hdist⟩ => by
        have hyf := hfinish y hy
        omega
    simp [hx, hempty]

theorem short_window_circle_edge_count (S : Finset ℤ) (l start finish : ℤ) (hl : 0 ≤ l)
    (hwindow : ∀ x ∈ S, start ≤ x ∧ x ≤ finish)
    (hspan : finish < start + 2*l)
    (G : SimpleGraph S) [DecidableRel G.Adj]
    (hAdj : ∀ u v : S, G.Adj u v ↔ l < |v.val-u.val| ∧ |v.val-u.val| < 2*l) :
    G.edgeSet.ncard = ∑ x ∈ earlier S (finish-l), (outgoing S l x).card := by
  apply induced_edge_count_eq_outgoing S l finish hl (fun x hx => (hwindow x hx).2) G
  intro u v
  have hu := hwindow u.val u.property
  have hv := hwindow v.val v.property
  have habs : |v.val-u.val| < 2*l :=
    abs_lt.mpr ⟨by omega, by omega⟩
  rw [hAdj, and_iff_left habs]

end AndrasfaiCircle
