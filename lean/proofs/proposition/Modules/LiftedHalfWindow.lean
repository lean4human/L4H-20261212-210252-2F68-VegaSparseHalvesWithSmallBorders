import CircularCounting
import Mathlib.Data.Int.ModEq

namespace AndrasfaiCircle

def liftedWindow (points : Finset ℤ) (period start : ℤ) (length : ℕ) : Finset ℤ :=
  (Finset.Ico start (start + length)).filter (fun x => x % period ∈ points)

theorem mem_liftedWindow (points : Finset ℤ) (period start : ℤ) (length : ℕ) (x : ℤ) :
    x ∈ liftedWindow points period start length ↔
      start ≤ x ∧ x < start + length ∧ x % period ∈ points := by
  simp [liftedWindow, and_assoc]

theorem emod_injOn_period (p a : ℤ) :
    Set.InjOn (fun x : ℤ => x % p) (Set.Ico a (a+p)) := by
  intro x hx y hy hmod
  have hordered (z w : ℤ) (hz : z ∈ Set.Ico a (a+p)) (hw : w ∈ Set.Ico a (a+p))
      (hwz : z ≤ w) (hm : w % p = z % p) : w = z := by
    have hz' : a ≤ z ∧ z < a+p := hz
    have hw' : a ≤ w ∧ w < a+p := hw
    have hd := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm
    have hl : 0 ≤ w-z := by omega
    have hu : w-z < p := by omega
    rw [Int.emod_eq_of_lt hl hu] at hd
    omega
  rcases le_total x y with h | h
  · exact (hordered x y hx hy h hmod.symm).symm
  · exact hordered y x hy hx h hmod

theorem liftedWindow_full_card (points : Finset ℤ) (p a : ℤ) (hp : 0 < p)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) p) :
    (liftedWindow points p a p.toNat).card = points.card := by
  have hcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp.le
  have hi : Set.InjOn (fun x : ℤ => x % p) (↑(liftedWindow points p a p.toNat)) := by
    apply (emod_injOn_period p a).mono
    intro x hx
    have h := (mem_liftedWindow points p a p.toNat x).mp hx
    change a ≤ x ∧ x < a+p
    simpa only [hcast] using And.intro h.1 h.2.1
  have himage : (liftedWindow points p a p.toNat).image (fun x => x % p) = points := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ((mem_liftedWindow points p a p.toNat x).mp hx).2.2
    · intro hy
      have hres : y ∈ (Finset.Ico a (a+p)).image (· % p) := by
        rw [Int.image_Ico_emod a p hp.le]
        exact hpoints hy
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hres
      have hr := Finset.mem_Ico.mp hx
      refine Finset.mem_image.mpr ⟨x, ?_, heq⟩
      exact (mem_liftedWindow points p a p.toNat x).mpr
        ⟨hr.1, by simpa only [hcast] using hr.2, by simpa only [heq] using hy⟩
  exact (Finset.card_image_iff.mpr hi).symm.trans (congrArg Finset.card himage)

theorem liftedWindow_succ (points : Finset ℤ) (p a : ℤ) (m : ℕ) :
    (liftedWindow points p a (m+1)).card ≤ (liftedWindow points p a m).card + 1 := by
  have hsub : liftedWindow points p a (m+1) ⊆ insert (a+m) (liftedWindow points p a m) := by
    intro x hx
    have h := (mem_liftedWindow points p a (m+1) x).mp hx
    by_cases htop : x = a+m
    · exact Finset.mem_insert.mpr (Or.inl htop)
    · refine Finset.mem_insert.mpr (Or.inr ((mem_liftedWindow points p a m x).mpr ?_))
      push_cast at h
      exact ⟨h.1, by omega, h.2.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem liftedWindow_card_intermediate (points : Finset ℤ) (p a : ℤ) (m k : ℕ)
    (h : k ≤ (liftedWindow points p a m).card) :
    ∃ length ≤ m, (liftedWindow points p a length).card = k := by
  induction m with
  | zero =>
    have hz : k = 0 := by simpa [liftedWindow] using h
    exact ⟨0, le_rfl, by simp [liftedWindow, hz]⟩
  | succ m ih =>
    by_cases h' : k ≤ (liftedWindow points p a m).card
    · obtain ⟨n, hn, heq⟩ := ih h'
      exact ⟨n, hn.trans (Nat.le_succ _), heq⟩
    · exact ⟨m+1, le_rfl, by
        have hs := liftedWindow_succ points p a m
        omega⟩

theorem liftedWindow_card_add (points : Finset ℤ) (p a : ℤ) (m n : ℕ) :
    (liftedWindow points p a (m+n)).card =
      (liftedWindow points p a m).card + (liftedWindow points p (a+m) n).card := by
  let left := liftedWindow points p a m
  let right := liftedWindow points p (a+m) n
  have hdis : Disjoint left right := by
    refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    exact (not_lt_of_ge ((mem_liftedWindow points p (a+m) n x).mp hy).1)
      ((mem_liftedWindow points p a m x).mp hx).2.1
  have hunion : liftedWindow points p a (m+n) = left ∪ right := by
    ext x
    simp only [left, right, Finset.mem_union, mem_liftedWindow, Nat.cast_add]
    constructor
    · intro hx
      by_cases hx' : x < a+m
      · exact Or.inl ⟨hx.1, hx', hx.2.2⟩
      · exact Or.inr ⟨by omega, by omega, hx.2.2⟩
    · rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩) <;> exact ⟨by omega, by omega, h₃⟩
  rw [hunion, Finset.card_union_of_disjoint hdis]

theorem short_lifted_half_exists (points : Finset ℤ) (l k : ℕ) (a : ℤ)
    (hl : 0 < l) (htotal : points.card = 2*k)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (hthird : (liftedWindow points (3*(l : ℤ)) (a+2*(l : ℤ)) l).card ≤ k) :
    ∃ length ≤ 2*l, (liftedWindow points (3*(l : ℤ)) a length).card = k := by
  have hp : 0 < 3*(l : ℤ) := by exact_mod_cast (show 0 < 3*l by omega)
  have hlen : (3*(l : ℤ)).toNat = 2*l+l := by omega
  have hfull := liftedWindow_full_card points (3*(l : ℤ)) a hp hpoints
  rw [hlen, liftedWindow_card_add, htotal] at hfull
  push_cast at hfull
  apply liftedWindow_card_intermediate
  omega

end AndrasfaiCircle
