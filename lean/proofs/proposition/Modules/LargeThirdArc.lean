import CircleWindowTransport

open scoped BigOperators

namespace AndrasfaiCircle

private theorem suffix_card_intermediate (points : Finset ℤ) (p b : ℤ) (m k : ℕ)
    (h : k ≤ (liftedWindow points p (b-(m : ℤ)) m).card) :
    ∃ q ≤ m, (liftedWindow points p (b-(q : ℤ)) q).card = k := by
  induction m with
  | zero =>
    have hz : k = 0 := by simpa [liftedWindow] using h
    exact ⟨0, le_rfl, by simp [liftedWindow, hz]⟩
  | succ m ih =>
    by_cases hb : k ≤ (liftedWindow points p (b-(m : ℤ)) m).card
    · obtain ⟨q, hq, hcard⟩ := ih hb
      exact ⟨q, hq.trans (Nat.le_succ _), hcard⟩
    · refine ⟨m+1, le_rfl, ?_⟩
      have hs : liftedWindow points p (b-((m+1 : ℕ) : ℤ)) (m+1) ⊆
          insert (b-((m+1 : ℕ) : ℤ)) (liftedWindow points p (b-(m : ℤ)) m) := by
        intro x hx
        obtain ⟨ha, hb', hx'⟩ := (mem_liftedWindow _ _ _ _ _).mp hx
        by_cases he : x = b-((m+1 : ℕ) : ℤ)
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr ((mem_liftedWindow _ _ _ _ _).mpr
            ⟨by omega, by omega, hx'⟩))
      have hle := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
      omega

private theorem forward_card_first_hit (points : Finset ℤ) (p b : ℤ) (m k : ℕ)
    (hk : 0 < k) (h : k ≤ (liftedWindow points p b m).card) :
    ∃ q ≤ m, 0 < q ∧ (liftedWindow points p b q).card = k ∧
      (b+(q : ℤ)-1)%p ∈ points := by
  obtain ⟨q, hq, hc⟩ := liftedWindow_card_intermediate points p b m k h
  have hex : ∃ q, q ≤ m ∧ (liftedWindow points p b q).card = k := ⟨q, hq, hc⟩
  have hmin := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra hn
    have hz : Nat.find hex = 0 := by omega
    have hcard := hmin.2
    rw [hz] at hcard
    simp [liftedWindow] at hcard
    omega
  refine ⟨Nat.find hex, hmin.1, hpos, hmin.2, ?_⟩
  by_contra hn
  have heq : liftedWindow points p b (Nat.find hex-1) =
      liftedWindow points p b (Nat.find hex) := by
    ext x
    simp only [mem_liftedWindow]
    constructor
    · rintro ⟨hx, hy, hz⟩
      exact ⟨hx, by omega, hz⟩
    · rintro ⟨hx, hy, hz⟩
      refine ⟨hx, ?_, hz⟩
      by_contra htop
      have hx' : x = b+((Nat.find hex : ℕ) : ℤ)-1 := by omega
      exact hn (hx' ▸ hz)
  have hprev := Nat.find_min hex (show Nat.find hex-1 < Nat.find hex by omega)
  exact hprev ⟨by omega, by rw [heq, hmin.2]⟩

private theorem large_arc_window (points : Finset ℤ) (l t : ℕ) (a : ℤ)
    (hl : 0 < l) (htotal : points.card = 10*t)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (hlarge : 4*t ≤ (liftedWindow points (3*(l : ℤ)) a l).card)
    (hmax : ∀ x : ℤ, (liftedWindow points (3*(l : ℤ)) x l).card ≤
      (liftedWindow points (3*(l : ℤ)) a l).card) :
    ∃ b : ℤ, ∃ m ≤ 2*l, (liftedWindow points (3*(l : ℤ)) b m).card = 5*t ∧
      (∑ x ∈ earlier (liftedWindow points (3*(l : ℤ)) b m) (b+(m : ℤ)-1-(l : ℤ)),
        (outgoing (liftedWindow points (3*(l : ℤ)) b m) (l : ℤ) x).card) ≤ 2*t^2 := by
  let L : ℤ := l
  let p : ℤ := 3*L
  let base := liftedWindow points p a l
  let A := base.card
  change 4*t ≤ A at hlarge
  change (∀ x : ℤ, (liftedWindow points p x l).card ≤ A) at hmax
  by_cases hsmall : 5*t ≤ A
  · obtain ⟨m, hm, hc⟩ := liftedWindow_card_intermediate points p a l (5*t) hsmall
    refine ⟨a, m, by omega, hc, ?_⟩
    have hempty : earlier (liftedWindow points p a m) (a+(m : ℤ)-1-L) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have ht := (Finset.mem_filter.mp hx)
      have hb := ((mem_liftedWindow _ _ _ _ _).mp ht.1).1
      dsimp [L] at *
      omega
    change (∑ x ∈ earlier (liftedWindow points p a m) (a+(m : ℤ)-1-L),
        (outgoing (liftedWindow points p a m) L x).card) ≤ _
    rw [hempty, Finset.sum_empty]
    exact Nat.zero_le _
  let k := 5*t-A
  have hk : 0 < k := by dsimp [k]; omega
  have hA : A+k = 5*t := by dsimp [k]; omega
  have hp : 0 < p := by dsimp [p,L]; omega
  have hpNat : p.toNat = l+l+l := by dsimp [p,L]; omega
  have hfull := liftedWindow_full_card points p a hp hpoints
  rw [hpNat, liftedWindow_card_add, liftedWindow_card_add, htotal] at hfull
  have hsum : A + (liftedWindow points p (a+L) l).card +
      (liftedWindow points p (a+2*L) l).card = 10*t := by
    simpa only [A, base, L, Nat.cast_add, ← add_assoc, two_mul] using hfull
  have hmid := hmax (a+L)
  have hlast := hmax (a+2*L)
  have hrAvail : k ≤ (liftedWindow points p (a+L) l).card := by omega
  have hsAvail : k ≤ (liftedWindow points p (a+p-(l : ℤ)) l).card := by
    rw [show a+p-(l : ℤ)=a+2*L by dsimp [p,L]; omega]
    omega
  obtain ⟨qR, hqR, hqRpos, hR, hRtop⟩ :=
    forward_card_first_hit points p (a+L) l k hk hrAvail
  obtain ⟨qL, hqL, hS⟩ := suffix_card_intermediate points p (a+p) l k hsAvail
  let r := a+L+(qR : ℤ)-1
  let s := a+p-(qL : ℤ)
  let R := liftedWindow points p (a+L) qR
  let S := liftedWindow points p s qL
  let m := l+qR
  let gap := (s-(r+1)).toNat
  let M := liftedWindow points p (r+1) gap
  have hm : m ≤ 2*l := by dsimp [m]; omega
  have hgapLe : r+1 ≤ s := by dsimp [r,s,p,L]; omega
  have hgap : r+1+(gap : ℤ) = s := by
    dsimp [gap]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hr : a+(m : ℤ) = r+1 := by dsimp [m,r,L]; omega
  have hpSplit : p.toNat = m+gap+qL := by
    have h := Int.toNat_of_nonneg hp.le
    dsimp [s] at hgap
    omega
  have hpart := liftedWindow_full_card points p a hp hpoints
  rw [hpSplit, liftedWindow_card_add, liftedWindow_card_add, htotal] at hpart
  have hpart' : A+R.card+M.card+S.card = 10*t := by
    simp only [Nat.cast_add] at hpart
    have hs' : a + ((m : ℤ)+(gap : ℤ)) = s := by omega
    have hsplit := liftedWindow_card_add points p a l qR
    change (liftedWindow points p a m).card = A + R.card at hsplit
    rw [hr, hs', hsplit] at hpart
    exact hpart
  change R.card = k at hR
  change S.card = k at hS
  have hM : M.card = A := by omega
  have hsep : r+L < s := by
    by_contra hn
    have hnot : r ∉ M := by
      intro h
      have hb := ((mem_liftedWindow _ _ _ _ _).mp h).1
      omega
    have hsub : insert r M ⊆ liftedWindow points p r l := by
      intro x hx
      apply (mem_liftedWindow _ _ _ _ _).mpr
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        exact ⟨le_rfl, by dsimp [L] at *; omega, hRtop⟩
      · obtain ⟨h₁, h₂, h₃⟩ := (mem_liftedWindow _ _ _ _ _).mp hx
        rw [hgap] at h₂
        exact ⟨by omega, by dsimp [L] at *; omega, h₃⟩
    have hc := (Finset.card_le_card hsub).trans (hmax r)
    rw [Finset.card_insert_of_notMem hnot, hM] at hc
    omega
  let low := earlier base (r-L)
  let high := base.filter (fun x => s-2*L < x)
  have hd : Disjoint low high := by
    refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    omega
  have hcover : low ∪ high ⊆ base := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hcards := Finset.card_le_card hcover
  rw [Finset.card_union_of_disjoint hd] at hcards
  let U := liftedWindow points p a m
  let n := qL+l
  let W := liftedWindow points p s n
  have hn : n ≤ 2*l := by dsimp [n]; omega
  have hsEnd : s+(qL : ℤ) = a+p := by dsimp [s]; omega
  have hsW : s+(n : ℤ) = a+p+L := by dsimp [s,n,L]; omega
  have hcU : U.card = 5*t := by
    change (liftedWindow points p a (l+qR)).card = 5*t
    rw [liftedWindow_card_add]
    exact (congrArg (A+·) hR).trans hA
  have hshift : (liftedWindow points p (a+p) l).card = A := by
    rw [← liftedWindow_mod_start_card, show (a+p)%p = a%p by
      simpa only [mul_one] using (Int.add_mul_emod_self_left a p 1)]
    exact liftedWindow_mod_start_card points p a l
  have hcW : W.card = 5*t := by
    change (liftedWindow points p s (qL+l)).card = 5*t
    rw [liftedWindow_card_add, hsEnd, hshift, hS]
    omega
  have hUearly : earlier U (r-L) ⊆ low := by
    intro x hx
    obtain ⟨hx, hsmallx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, _, hmod⟩ := (mem_liftedWindow _ _ _ _ _).mp hx
    have hrBound : r < a+2*L := by dsimp [r,L]; omega
    apply Finset.mem_filter.mpr
    exact ⟨(mem_liftedWindow _ _ _ _ _).mpr ⟨ha, by dsimp [L] at *; omega, hmod⟩, hsmallx⟩
  have hUout (x : ℤ) (hx : x ∈ earlier U (r-L)) : (outgoing U L x).card ≤ k := by
    have hx' := ((mem_liftedWindow _ _ _ _ _).mp (Finset.mem_filter.mp hx).1).1
    rw [← hR]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hupper, hmod⟩ := (mem_liftedWindow _ _ _ _ _).mp hy
    exact (mem_liftedWindow _ _ _ _ _).mpr ⟨by omega, by dsimp [m,L] at *; omega, hmod⟩
  have hU : ∑ x ∈ earlier U (r-L), (outgoing U L x).card ≤ low.card*k := by
    calc
      _ ≤ ∑ _x ∈ earlier U (r-L), k := Finset.sum_le_sum hUout
      _ = (earlier U (r-L)).card*k := by simp
      _ ≤ low.card*k := Nat.mul_le_mul_right k (Finset.card_le_card hUearly)
  have hWearly : earlier W (a+p-1) ⊆ S := by
    intro x hx
    obtain ⟨hx, hsmallx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, _, hmod⟩ := (mem_liftedWindow _ _ _ _ _).mp hx
    exact (mem_liftedWindow _ _ _ _ _).mpr ⟨hlo, by omega, hmod⟩
  have hWout (x : ℤ) (hx : x ∈ earlier W (a+p-1)) : (outgoing W L x).card ≤ high.card := by
    have hx' := ((mem_liftedWindow _ _ _ _ _).mp (Finset.mem_filter.mp hx).1).1
    let shift : ℤ ↪ ℤ := addRightEmbedding (-p)
    have hsub : (outgoing W L x).map shift ⊆ high := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hz, hdist⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hup, hmod⟩ := (mem_liftedWindow _ _ _ _ _).mp hz
      have hlow : a ≤ z-p := by dsimp [s,L,p] at *; omega
      have htop : z-p < a+(l : ℤ) := by rw [hsW] at hup; dsimp [L] at *; omega
      have hmod' : (z-p)%p ∈ points := by
        rw [show z-p=z+p*(-1) by ring, Int.add_mul_emod_self_left]
        exact hmod
      apply Finset.mem_filter.mpr
      change z-p ∈ base ∧ s-2*L < z-p
      refine ⟨(mem_liftedWindow _ _ _ _ _).mpr ⟨hlow, htop, hmod'⟩, ?_⟩
      dsimp [p] at *
      omega
    simpa only [Finset.card_map] using Finset.card_le_card hsub
  have hW : ∑ x ∈ earlier W (a+p-1), (outgoing W L x).card ≤ high.card*k := by
    calc
      _ ≤ ∑ _x ∈ earlier W (a+p-1), high.card := Finset.sum_le_sum hWout
      _ = (earlier W (a+p-1)).card*high.card := by simp
      _ ≤ high.card*k := by
        rw [Nat.mul_comm high.card, ← hS]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card hWearly)
  have hmul : A*k ≤ 4*t^2 := by
    have hk' : k ≤ t := by omega
    have hscale := Nat.mul_le_mul_right k (show A ≤ 4*t+(t-k) by omega)
    have hdiff := Nat.mul_le_mul_left (t-k) hk'
    rw [Nat.add_mul] at hscale
    have h4 : 4*t*(t-k) = 4*t*t - 4*t*k := Nat.mul_sub _ _ _
    have hdiff' : (t-k)*k ≤ 4*t*(t-k) := by
      calc
        _ ≤ (t-k)*t := hdiff
        _ ≤ (t-k)*(4*t) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_comm _ _
    rw [h4] at hdiff'
    have hmono' : 4*t*k ≤ 4*t*t := Nat.mul_le_mul_left _ hk'
    rw [pow_two, ← Nat.mul_assoc]
    omega
  have hcombined : low.card*k + high.card*k ≤ 4*t^2 := by
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ hcards).trans hmul
  by_cases hright : low.card*k ≤ 2*t^2
  · refine ⟨a, m, hm, hcU, ?_⟩
    change ∑ x ∈ earlier U (a+(m : ℤ)-1-L), (outgoing U L x).card ≤ _
    rw [hr, show r+1-1-L=r-L by omega]
    exact hU.trans hright
  · refine ⟨s, n, hn, hcW, ?_⟩
    change ∑ x ∈ earlier W (s+(n : ℤ)-1-L), (outgoing W L x).card ≤ _
    rw [hsW, show a+p+L-1-L=a+p-1 by omega]
    exact hW.trans (by omega)

theorem sparse_half_for_third_arcs (points : Finset ℤ) (l t : ℕ)
    (hl : 0 < l) (htotal : points.card = 10*t)
    (hpoints : points ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)))
    (G : SimpleGraph points)
    (hAdj : ∀ u v : points, G.Adj u v ↔
      (l : ℤ) < (v.val-u.val)%(3*(l : ℤ)) ∧ (v.val-u.val)%(3*(l : ℤ)) < 2*(l : ℤ)) :
    ∃ half : Finset points, half.card = 5*t ∧
      (G.induce (half : Set points)).edgeSet.ncard ≤ 2*t^2 := by
  by_cases hsmall : ∀ a : ℤ, (liftedWindow points (3*(l : ℤ)) a l).card ≤ 4*t
  · exact sparse_half_for_small_third_arcs points l t hl htotal hpoints hsmall G hAdj
  push Not at hsmall
  obtain ⟨w, hw⟩ := hsmall
  let p : ℤ := 3*(l : ℤ)
  have hp : 0 < p := by dsimp [p]; omega
  have hnonempty : (Finset.Ico (0 : ℤ) p).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hp⟩⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.Ico (0 : ℤ) p)
    (fun x => (liftedWindow points p x l).card) hnonempty
  have hmax (x : ℤ) : (liftedWindow points p x l).card ≤ (liftedWindow points p a l).card := by
    rw [← liftedWindow_mod_start_card points p x l]
    exact ha _ (Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩)
  obtain ⟨b, m, hm, hcard, hcount⟩ := large_arc_window points l t a hl htotal hpoints
    (by
      change 4*t ≤ (liftedWindow points p a l).card
      change 4*t < (liftedWindow points p w l).card at hw
      exact hw.le.trans (hmax w)) hmax
  obtain ⟨S, hS, he⟩ := lift_circle_window_to_induced points l m b hl hm G hAdj
  exact ⟨S, hS.trans hcard, he.trans_le hcount⟩

end AndrasfaiCircle
