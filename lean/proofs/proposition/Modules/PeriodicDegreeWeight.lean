import PeriodicWindowWeights

open scoped BigOperators

namespace AndrasfaiCircle

theorem liftedWindow_card_eq_residue_filter (points : Finset ℤ) (p a : ℤ) (m : ℕ)
    (hp : 0 < p) (hm : (m : ℤ) ≤ p)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) p) :
    (liftedWindow points p a m).card = (points.filter (fun y => (y-a)%p < m)).card := by
  have hi : Set.InjOn (fun x : ℤ => x%p) (↑(liftedWindow points p a m)) := by
    apply (emod_injOn_period p a).mono
    intro x hx
    have hx' := (mem_liftedWindow points p a m x).mp hx
    change a ≤ x ∧ x < a+p
    exact ⟨hx'.1, hx'.2.1.trans_le (by omega)⟩
  have he : (liftedWindow points p a m).image (fun x => x%p) =
      points.filter (fun y => (y-a)%p < m) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (mem_liftedWindow points p a m x).mp hx
      have hxmod : (x%p-a)%p = (x-a)%p := by
        calc
          (x%p-a)%p = (x%p-a%p)%p := by rw [Int.sub_emod (x%p) a p, Int.emod_emod]
          _ = (x-a)%p := (Int.sub_emod x a p).symm
      rw [hxmod, Int.emod_eq_of_lt (by omega : 0 ≤ x-a) (by omega : x-a < p)]
      exact ⟨hx'.2.2, by omega⟩
    · intro hy
      obtain ⟨hy₀, hyp⟩ := Finset.mem_Ico.mp (hpoints hy.1)
      let x := a+(y-a)%p
      have hxmod : x%p = y := by
        dsimp [x]
        calc
          (a+(y-a)%p)%p = (a%p+(y-a)%p)%p := by
            rw [Int.add_emod a ((y-a)%p) p, Int.emod_emod]
          _ = (a+(y-a))%p := (Int.add_emod a (y-a) p).symm
          _ = y := by rw [show a+(y-a)=y by omega, Int.emod_eq_of_lt hy₀ hyp]
      refine ⟨x, (mem_liftedWindow points p a m x).mpr ⟨?_, ?_, hxmod.symm ▸ hy.1⟩, hxmod⟩
      · dsimp [x]
        exact le_add_of_nonneg_right (Int.emod_nonneg _ hp.ne')
      · dsimp [x]
        exact Int.add_lt_add_left hy.2 a
  exact (Finset.card_image_iff.mpr hi).symm.trans (congrArg Finset.card he)

private theorem opposite_mod_diff (p x y : ℤ) (hp : 0 < p) (h : (y-x)%p ≠ 0) :
    (x-y)%p = p-(y-x)%p := by
  have hd := Int.emod_add_mul_ediv (y-x) p
  have heq : x-y = (p-(y-x)%p)+p*(-((y-x)/p)-1) := by
    rw [mul_sub, mul_neg, mul_one]
    omega
  have h₀ := Int.emod_nonneg (y-x) hp.ne'
  have hp' := Int.emod_lt_of_pos (y-x) hp
  conv_lhs => rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem directions_partition (l : ℕ) (x y : ℤ)
    (hl : 0 < l)
    (hx : 0 ≤ x ∧ x < 3*(l : ℤ)) (hy : 0 ≤ y ∧ y < 3*(l : ℤ)) :
    let p := 3*(l : ℤ)
    (if (y-x)%p ≤ l then (1 : ℝ) else 0) +
      (if (x-y)%p ≤ l then (1 : ℝ) else 0) +
      (if (l : ℤ) < (y-x)%p ∧ (y-x)%p < 2*(l : ℤ) then (1 : ℝ) else 0) =
      1 + (if x = y then (1 : ℝ) else 0) := by
  dsimp
  let p := 3*(l : ℤ)
  have hp : 0 < p := by dsimp [p]; omega
  by_cases hxy : x = y
  · subst y
    simp
  have hne : (y-x)%p ≠ 0 := by
    intro hzero
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hzero
    rw [Int.emod_eq_of_lt hy.1 hy.2, Int.emod_eq_of_lt hx.1 hx.2] at hmod
    exact hxy hmod.symm
  rw [opposite_mod_diff p x y hp hne]
  dsimp [p]
  by_cases hlo : (y-x)%(3*(l : ℤ)) ≤ l
  · have hh : ¬ 3*(l : ℤ)-(y-x)%(3*(l : ℤ)) ≤ l := by omega
    have hm : ¬ (l : ℤ) < (y-x)%(3*(l : ℤ)) := by omega
    simp [hxy, hlo, hh, hm]
  · by_cases hhi : (y-x)%(3*(l : ℤ)) < 2*(l : ℤ)
    · have hh : ¬ 3*(l : ℤ)-(y-x)%(3*(l : ℤ)) ≤ l := by omega
      have hm : (l : ℤ) < (y-x)%(3*(l : ℤ)) := by omega
      simp [hxy, hlo, hh, hm, hhi]
    · have hh : 3*(l : ℤ)-(y-x)%(3*(l : ℤ)) ≤ l := by omega
      simp [hxy, hlo, hh, hhi]

def middle_count (points : Finset ℤ) (l : ℕ) (x : ℤ) : ℕ :=
  (points.filter (fun y => (l : ℤ) < (y-x)%(3*(l : ℤ)) ∧
    (y-x)%(3*(l : ℤ)) < 2*(l : ℤ))).card

theorem period_weight_nonnegative_of_middle_bound (points : Finset ℤ) (l t : ℕ)
    (hl : 0 < l) (ht : points.card = 10*t)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (hmid : ∀ x ∈ points, middle_count points l x ≤ 4*t) :
    0 ≤ periodSum (3*(l : ℤ)) (circleWeight points (3*(l : ℤ)) l t) := by
  let p := 3*(l : ℤ)
  have hp : 0 < p := by dsimp [p]; omega
  let front (x y : ℤ) : ℝ := if (y-x)%p ≤ l then 1 else 0
  let mid (x y : ℤ) : ℝ := if (l : ℤ) < (y-x)%p ∧ (y-x)%p < 2*(l : ℤ) then 1 else 0
  have hf (x : ℤ) : ((liftedWindow points p x (l+1)).card : ℝ) = ∑ y ∈ points, front x y := by
    rw [liftedWindow_card_eq_residue_filter points p x (l+1) hp (by dsimp [p]; push_cast; omega) hpoints]
    unfold front
    have hlt (y : ℤ) : (y-x)%p ≤ (l : ℤ) ↔ (y-x)%p < (l+1 : ℕ) := by omega
    simp only [hlt]
    rw [← Finset.sum_filter]
    simp
  have hm (x : ℤ) : (middle_count points l x : ℝ) = ∑ y ∈ points, mid x y := by
    unfold middle_count mid p
    rw [← Finset.sum_filter]
    simp
  have hpoint (x : ℤ) (hx : x ∈ points) :
      (∑ y ∈ points, front x y) + (∑ y ∈ points, front y x) +
        ∑ y ∈ points, mid x y = (points.card : ℝ) + 1 := by
    simp only [← Finset.sum_add_distrib]
    calc
      (∑ y ∈ points, (front x y + front y x + mid x y)) =
          ∑ y ∈ points, (1 + if x = y then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        exact directions_partition l x y hl (Finset.mem_Ico.mp (hpoints hx))
          (Finset.mem_Ico.mp (hpoints hy))
      _ = _ := by simp [Finset.sum_add_distrib, hx]
  let f := ∑ x ∈ points, ∑ y ∈ points, front x y
  let g := ∑ x ∈ points, ∑ y ∈ points, mid x y
  have hswap : (∑ x ∈ points, ∑ y ∈ points, front y x) = f := Finset.sum_comm
  have hglobal : 2*f+g = (points.card : ℝ)*((points.card : ℝ)+1) := by
    calc
      2*f+g = ∑ x ∈ points, ((∑ y ∈ points, front x y) +
            (∑ y ∈ points, front y x) + ∑ y ∈ points, mid x y) := by
        simp only [Finset.sum_add_distrib, hswap]
        change 2*f+g = f+f+g
        ring
      _ = _ := by simp [Finset.sum_congr rfl hpoint, nsmul_eq_mul]
  have hg : g ≤ (points.card : ℝ)*(4*(t : ℝ)) := by
    calc
      g ≤ ∑ _ ∈ points, (4*(t : ℝ)) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        rw [← hm]
        exact_mod_cast hmid x hx
      _ = _ := by simp [nsmul_eq_mul]
  have hweight : periodSum p (circleWeight points p l t) =
      2*f - (1+6*(t : ℝ))*(points.card : ℝ) := by
    have hs : periodSum p (circleWeight points p l t) =
        ∑ x ∈ Finset.Ico (0 : ℤ) p, circleWeight points p l t x := by
      rw [Int.Ico_eq_finset_map, Finset.sum_map]
      simp [periodSum]
    rw [hs]
    unfold circleWeight
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
      Finset.inter_eq_left.mpr hpoints]
    simp_rw [hf]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change 2*f - (points.card : ℝ)*1 - 6*((points.card : ℝ)*(t : ℝ)) = _
    ring
  have hreal : (points.card : ℝ) = 10*(t : ℝ) := by exact_mod_cast ht
  change 0 ≤ periodSum p (circleWeight points p l t)
  rw [hweight]
  nlinarith only [hglobal, hg, hreal, congrArg (fun r : ℝ => r * (points.card : ℝ)) hreal]

theorem middle_count_le_third_arc (points : Finset ℤ) (l : ℕ) (x : ℤ)
    (hl : 0 < l) (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ))) :
    middle_count points l x ≤ (liftedWindow points (3*(l : ℤ)) (x+(l : ℤ)) l).card := by
  let p := 3*(l : ℤ)
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hp : 0 < p := by dsimp [p]; omega
  rw [liftedWindow_card_eq_residue_filter points p (x+(l : ℤ)) l hp (by dsimp [p]; omega) hpoints]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy, hd₁, hd₂⟩ := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  refine ⟨hy, ?_⟩
  change (l : ℤ) < (y-x)%p at hd₁
  change (y-x)%p < 2*(l : ℤ) at hd₂
  have hshift : (y-(x+(l : ℤ)))%p = (y-x)%p - (l : ℤ) := by
    rw [show y-(x+(l : ℤ)) = (y-x)-(l : ℤ) by omega, Int.sub_emod,
      Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ l) (by dsimp [p]; omega : (l : ℤ) < p)]
    exact Int.emod_eq_of_lt (by omega) (by dsimp [p] at *; omega)
  rw [hshift]
  omega

theorem exists_sparse_lifted_window_of_short_arcs (points : Finset ℤ) (l t : ℕ)
    (hl : 0 < l) (htotal : points.card = 10*t)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (hthird : ∀ a : ℤ, (liftedWindow points (3*(l : ℤ)) a l).card ≤ 4*t) :
    ∃ a ∈ Finset.Ico (0 : ℤ) (3*(l : ℤ)), ∃ length ≤ 2*l,
      let win := liftedWindow points (3*(l : ℤ)) a length
      win.card = 5*t ∧
      (∑ x ∈ earlier win (a+(length : ℤ)-1-(l : ℤ)), ((outgoing win l x).card : ℝ)) ≤
        2*(t : ℝ)^2 := by
  apply exists_sparse_lifted_window_of_total_weight points l t hl htotal hpoints
  · intro a
    exact (hthird (a+2*(l : ℤ))).trans (by omega)
  · apply period_weight_nonnegative_of_middle_bound points l t hl htotal hpoints
    intro x _
    exact (middle_count_le_third_arc points l x hl hpoints).trans (hthird (x+(l : ℤ)))


end AndrasfaiCircle
