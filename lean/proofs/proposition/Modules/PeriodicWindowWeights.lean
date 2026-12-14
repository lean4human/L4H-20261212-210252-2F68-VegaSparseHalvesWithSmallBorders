import LiftedHalfWindow
import WindowCounting

open scoped BigOperators

namespace AndrasfaiCircle

private theorem liftedWindow_shift_card (points : Finset ℤ) (p a q : ℤ) (n : ℕ) :
    (liftedWindow points p (a+p*q) n).card = (liftedWindow points p a n).card := by
  let s : ℤ ↪ ℤ := addRightEmbedding (p*q)
  have hmap : (liftedWindow points p a n).map s = liftedWindow points p (a+p*q) n := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have h := (mem_liftedWindow points p a n y).mp hy
      apply (mem_liftedWindow points p (a+p*q) n _).mpr
      change a+p*q ≤ y+p*q ∧ y+p*q < a+p*q+n ∧ (y+p*q) % p ∈ points
      rw [Int.add_mul_emod_self_left]
      exact ⟨by omega, by omega, h.2.2⟩
    · intro hx
      have h := (mem_liftedWindow points p (a+p*q) n x).mp hx
      refine Finset.mem_map.mpr ⟨x-p*q, ?_, ?_⟩
      · apply (mem_liftedWindow points p a n _).mpr
        have hmod : (x-p*q) % p = x % p := by
          rw [show x-p*q = x+p*(-q) by ring, Int.add_mul_emod_self_left]
        exact ⟨by omega, by omega, hmod.symm ▸ h.2.2⟩
      · change x-p*q+p*q = x
        omega
  rw [← hmap, Finset.card_map]

theorem liftedWindow_mod_start_card (points : Finset ℤ) (p x : ℤ) (n : ℕ) :
    (liftedWindow points p (x % p) n).card = (liftedWindow points p x n).card := by
  have h := liftedWindow_shift_card points p (x%p) (x/p) n
  rw [Int.emod_add_mul_ediv] at h
  exact h.symm

noncomputable def circleWeight (points : Finset ℤ) (p : ℤ) (l : ℕ) (t : ℝ) (x : ℤ) : ℝ :=
  if x ∈ points then 2*((liftedWindow points p x (l+1)).card : ℝ)-1-6*t else 0

theorem weight_of_lifted_prefix (points : Finset ℤ) (p a : ℤ) (l length : ℕ)
    (t : ℝ) :
    let finish := a + (length : ℤ)-1
    let win := liftedWindow points p a length
    (∑ i ∈ Finset.range (finish-(l : ℤ)-a).toNat,
      circleWeight points p l t ((a+(i : ℤ)) % p)) =
      ∑ x ∈ earlier win (finish-(l : ℤ)),
        (2*((shortForward win l x).card : ℝ)-1-6*t) := by
  dsimp only
  let finish := a + (length : ℤ)-1
  let win := liftedWindow points p a length
  change (∑ i ∈ Finset.range (finish-(l : ℤ)-a).toNat,
      circleWeight points p l t ((a+(i : ℤ)) % p)) =
    ∑ x ∈ earlier win (finish-(l : ℤ)),
      (2*((shortForward win l x).card : ℝ)-1-6*t)
  have hmap :
      (∑ x ∈ Finset.Ico a (finish-(l : ℤ)), circleWeight points p l t (x%p)) =
      ∑ i ∈ Finset.range (finish-(l : ℤ)-a).toNat,
        circleWeight points p l t ((a+(i : ℤ))%p) := by
    rw [Int.Ico_eq_finset_map, Finset.sum_map]
    rfl
  rw [← hmap]
  have hfilter :
      (Finset.Ico a (finish-(l : ℤ))).filter (fun x => x%p ∈ points) =
        earlier win (finish-(l : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, earlier, win, mem_liftedWindow]
    dsimp [finish]
    constructor
    · intro hx
      exact ⟨⟨hx.1.1, by omega, hx.2⟩, hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2.2⟩
  simp only [circleWeight, liftedWindow_mod_start_card]
  rw [← Finset.sum_filter, hfilter]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' : x ∈ win ∧ x < finish-(l : ℤ) := Finset.mem_filter.mp hx
  have hmb := (mem_liftedWindow points p a length x).mp hx'.1
  have hshort : liftedWindow points p x (l+1) = shortForward win l x := by
    ext y
    simp only [mem_liftedWindow, shortForward, Finset.mem_filter, win, Nat.cast_add, Nat.cast_one]
    dsimp [finish] at hx'
    constructor
    · intro hy
      exact ⟨⟨by omega, by omega, hy.2.2⟩, hy.1, by omega⟩
    · intro hy
      exact ⟨hy.2.1, by omega, hy.1.2.2⟩
  rw [hshort]

theorem exists_sparse_lifted_window_of_total_weight (points : Finset ℤ) (l t : ℕ)
    (hl : 0 < l) (htotal : points.card = 10*t)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (hthird : ∀ a : ℤ, (liftedWindow points (3*(l : ℤ)) (a+2*(l : ℤ)) l).card ≤ 5*t)
    (hweight : 0 ≤ periodSum (3*(l : ℤ)) (circleWeight points (3*(l : ℤ)) l t)) :
    ∃ a ∈ Finset.Ico (0 : ℤ) (3*(l : ℤ)), ∃ length ≤ 2*l,
      let win := liftedWindow points (3*(l : ℤ)) a length
      win.card = 5*t ∧
      (∑ x ∈ earlier win (a+(length : ℤ)-1-(l : ℤ)), ((outgoing win l x).card : ℝ)) ≤
        2*(t : ℝ)^2 := by
  have hw (a : ℤ) : ∃ m ≤ 2*l, (liftedWindow points (3*(l : ℤ)) a m).card = 5*t :=
    short_lifted_half_exists points l (5*t) a hl (by omega) hpoints (hthird a)
  choose m hlen hcard using hw
  let p := 3*(l : ℤ)
  let finish (a : ℤ) := a + (m a : ℤ)-1
  have hp : 0 < p := by
    dsimp [p]
    omega
  obtain ⟨a, ha, he⟩ := exists_sparse_window p hp (circleWeight points p l t) hweight
    (fun a => (finish a-(l : ℤ)-a).toNat) t l (by omega)
    (fun a => liftedWindow points p a (m a)) finish
    (fun a _ => by exact_mod_cast hcard a)
    (fun a _ => weight_of_lifted_prefix points p a l (m a) t)
  exact ⟨a, ha, m a, hlen a, hcard a, he⟩

end AndrasfaiCircle
