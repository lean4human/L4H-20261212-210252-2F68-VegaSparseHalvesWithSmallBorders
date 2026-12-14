import PeriodicDegreeWeight
import WindowEdgeCount

open scoped BigOperators

namespace AndrasfaiCircle

theorem periodic_distance_in_period (l : ℕ) (u v : ℤ)
    (hl : 0 < l) (hspan : |v-u| < 3*(l : ℤ)) :
    (l : ℤ) < (v-u)%(3*(l : ℤ)) ∧ (v-u)%(3*(l : ℤ)) < 2*(l : ℤ) ↔
      (l : ℤ) < |v-u| ∧ |v-u| < 2*(l : ℤ) := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hspan' := abs_lt.mp hspan
  by_cases h : 0 ≤ v-u
  · rw [Int.emod_eq_of_lt h (by omega), abs_of_nonneg h]
  · have hneg : v-u < 0 := by omega
    have hrem : (v-u)%(3*(l : ℤ)) = v-u+3*(l : ℤ) := by
      calc
        (v-u)%(3*(l : ℤ)) = ((v-u+3*(l : ℤ))+(3*(l : ℤ))*(-1))%(3*(l : ℤ)) := by
          congr 1
          ring
        _ = v-u+3*(l : ℤ) := by
          rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem, abs_of_neg hneg]
    omega

theorem lift_circle_window_to_induced (points : Finset ℤ) (l len : ℕ) (a : ℤ)
    (hl : 0 < l) (hlen : len ≤ 2*l) (G : SimpleGraph points)
    (hAdj : ∀ u v : points, G.Adj u v ↔
      (l : ℤ) < (v.val-u.val)%(3*(l : ℤ)) ∧ (v.val-u.val)%(3*(l : ℤ)) < 2*(l : ℤ)) :
    let win := liftedWindow points (3*(l : ℤ)) a len
    ∃ half : Finset points, half.card = win.card ∧
      (G.induce (half : Set points)).edgeSet.ncard =
        ∑ x ∈ earlier win (a+(len : ℤ)-1-(l : ℤ)), (outgoing win (l : ℤ) x).card := by
  classical
  let p := 3*(l : ℤ)
  let win := liftedWindow points p a len
  let finish := a+(len : ℤ)-1
  have hlen' : (len : ℤ) ≤ 2*(l : ℤ) := by exact_mod_cast hlen
  have hspan : finish < a + 2*(l : ℤ) := by dsimp [finish]; omega
  have hwindow (x : ℤ) (hx : x ∈ win) : a ≤ x ∧ x ≤ finish := by
    have hh := (mem_liftedWindow points p a len x).mp hx
    exact ⟨hh.1, by dsimp [finish]; omega⟩
  have hp : 0 < p := by dsimp [p]; omega
  let f : win ↪ points :=
    ⟨fun x => ⟨x.val%p, ((mem_liftedWindow points p a len x.val).mp x.property).2.2⟩, by
      intro x y he
      apply Subtype.ext
      apply (emod_injOn_period p a)
        (show x.val ∈ Set.Ico a (a+p) from by
          have hh := hwindow x.val x.property
          change a ≤ x.val ∧ x.val < a+p
          exact ⟨hh.1, by dsimp [p, finish] at *; omega⟩)
        (show y.val ∈ Set.Ico a (a+p) from by
          have hh := hwindow y.val y.property
          change a ≤ y.val ∧ y.val < a+p
          exact ⟨hh.1, by dsimp [p, finish] at *; omega⟩)
      exact congrArg Subtype.val he⟩
  let half := (Finset.univ : Finset win).map f
  let g : win → half := fun w => ⟨f w, Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro w z hz
      apply f.injective
      exact congrArg Subtype.val hz
    · intro y
      obtain ⟨w, _, heq⟩ := Finset.mem_map.mp y.property
      exact ⟨w, Subtype.ext heq⟩
  let H := G.comap (f : win → points)
  let : DecidableRel H.Adj := Classical.decRel _
  let iso : H ≃g (G.induce (half : Set points)) :=
    { toEquiv := Equiv.ofBijective g hg
      map_rel_iff' := Iff.rfl }
  have hhalf : half.card = win.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hAdjWin (u v : win) : H.Adj u v ↔
      (l : ℤ) < |v.val-u.val| ∧ |v.val-u.val| < 2*(l : ℤ) := by
    have hu := hwindow u.val u.property
    have hv := hwindow v.val v.property
    have habs : |v.val-u.val| < 2*(l : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    change G.Adj (f u) (f v) ↔ _
    rw [hAdj]
    have heq : (v.val%p-u.val%p)%p = (v.val-u.val)%p := (Int.sub_emod _ _ _).symm
    change ((l : ℤ) < (v.val%p-u.val%p)%p ∧ (v.val%p-u.val%p)%p < 2*(l : ℤ)) ↔ _
    rw [heq]
    exact periodic_distance_in_period l u.val v.val hl (by
      have hlZ : (0 : ℤ) < l := by exact_mod_cast hl
      omega)
  refine ⟨half, hhalf, ?_⟩
  have hiso : H.edgeSet.ncard = (G.induce (half : Set points)).edgeSet.ncard := by
    simpa only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using iso.card_edgeFinset_eq
  rw [← hiso, short_window_circle_edge_count win l a finish (by omega) hwindow hspan H hAdjWin]

theorem sparse_half_for_small_third_arcs (points : Finset ℤ) (l t : ℕ)
    (hl : 0 < l) (htotal : points.card = 10*t)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (hthird : ∀ a : ℤ, (liftedWindow points (3*(l : ℤ)) a l).card ≤ 4*t)
    (G : SimpleGraph points)
    (hAdj : ∀ u v : points, G.Adj u v ↔
      (l : ℤ) < (v.val-u.val)%(3*(l : ℤ)) ∧ (v.val-u.val)%(3*(l : ℤ)) < 2*(l : ℤ)) :
    ∃ half : Finset points, half.card = 5*t ∧
      (G.induce (half : Set points)).edgeSet.ncard ≤ 2*t^2 := by
  classical
  obtain ⟨a, _, len, hlen, hwin, hedge⟩ :=
    exists_sparse_lifted_window_of_short_arcs points l t hl htotal hpoints hthird
  obtain ⟨half, hhalf, he⟩ := lift_circle_window_to_induced points l len a hl hlen G hAdj
  refine ⟨half, hhalf.trans hwin, ?_⟩
  rw [he]
  exact_mod_cast hedge

end AndrasfaiCircle
