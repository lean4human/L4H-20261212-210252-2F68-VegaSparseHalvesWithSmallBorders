import Target
import LargeThirdArc
import VegaDivisibleBridge

open AndrasfaiCircle

theorem VegaSparseHalf.ten_divisible_andrasfai_halves (V : Type) [Fintype V]
    (H : SimpleGraph V) (i : ℕ) (hi : 2 ≤ i)
    (hHom : Nonempty (H →g andrasfaiGraph i)) (hdiv : 10 ∣ Fintype.card V) :
    ∃ T : Finset V, 2*T.card = Fintype.card V ∧
      50*(H.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  obtain ⟨hom⟩ := hHom
  obtain ⟨t, ht⟩ := hdiv
  let N := Fintype.card V
  let numbering := Fintype.equivFin V
  let label : Fin N → Fin (3*i-1) := fun j => hom (numbering.symm j)
  let l := (andrasfaiPeriod N i).toNat
  have hperiod : 0 < andrasfaiPeriod N i := by
    change 0 < (4 * ((N : ℤ)+1)) * (3*(i : ℤ)-1)
    exact mul_pos (by omega) (by omega)
  have hlcast : (l : ℤ) = andrasfaiPeriod N i := Int.toNat_of_nonneg hperiod.le
  have hl : 0 < l := by omega
  let f : V → ℤ := fun v => 3*andrasfaiPosition label (numbering v)
  have hf : Function.Injective f := by
    intro u v huv
    apply numbering.injective
    apply andrasfaiPosition_injective label
    change 3*andrasfaiPosition label (numbering u) =
      3*andrasfaiPosition label (numbering v) at huv
    omega
  let p := Finset.univ.map (⟨f, hf⟩ : V ↪ ℤ)
  have hep : ∀ v, f v ∈ p := by
    intro v
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩
  let e : V ≃ p := Equiv.ofBijective (fun v => ⟨f v, hep v⟩) (by
    constructor
    · intro u v h
      exact hf (congrArg (fun x : p => x.val) h)
    · intro x
      obtain ⟨v, _, he⟩ := Finset.mem_map.mp x.property
      exact ⟨v, Subtype.ext he⟩)
  have he (x : p) : f (e.symm x) = x.val :=
    congrArg (fun z : p => z.val) (e.apply_symm_apply x)
  have hpcard : p.card = 10*t := by
    rw [Finset.card_map, Finset.card_univ, ht]
  have hp : p ⊆ Finset.Ico (0 : ℤ) (3*(l : ℤ)) := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    have hrange := andrasfaiPosition_in_period hi label (numbering v)
    apply Finset.mem_Ico.mpr
    change 0 ≤ 3*andrasfaiPosition label (numbering v) ∧
      3*andrasfaiPosition label (numbering v) < 3*(l : ℤ)
    omega
  let G := (andrasfaiGraph i).comap (fun x : p => hom (e.symm x))
  have hAdj (u v : p) : G.Adj u v ↔
      (l : ℤ) < (v.val-u.val)%(3*(l : ℤ)) ∧ (v.val-u.val)%(3*(l : ℤ)) < 2*(l : ℤ) := by
    have hu := Finset.mem_Ico.mp (hp u.property)
    have hv := Finset.mem_Ico.mp (hp v.property)
    have hspan : |v.val-u.val| < 3*(l : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    rw [periodic_distance_in_period l u.val v.val hl hspan]
    have hrep := andrasfai_circle_representation label (numbering (e.symm u)) (numbering (e.symm v))
    have hdist : |v.val-u.val| =
        3*|andrasfaiPosition label (numbering (e.symm v)) -
           andrasfaiPosition label (numbering (e.symm u))| := by
      rw [← he u, ← he v]
      change |3*andrasfaiPosition label (numbering (e.symm v)) -
          3*andrasfaiPosition label (numbering (e.symm u))| = _
      rw [← mul_sub, abs_mul, abs_of_nonneg (by decide : 0 ≤ (3 : ℤ))]
    rw [hdist, hlcast]
    simpa [G, label] using hrep
  obtain ⟨S, hS, hE⟩ := sparse_half_for_third_arcs p l t hl hpcard hp G hAdj
  let T := S.map e.symm.toEmbedding
  let g : S → T := fun x => ⟨e.symm x, Finset.mem_map.mpr ⟨x, x.property, rfl⟩⟩
  have hgb : Function.Bijective g := by
    constructor
    · intro x y hh
      exact Subtype.ext (e.symm.injective (congrArg (fun v : T => v.val) hh))
    · intro y
      obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  let G' := (andrasfaiGraph i).comap (fun v => hom v)
  let iso : G.induce (S : Set p) ≃g G'.induce (T : Set V) :=
    { toEquiv := Equiv.ofBijective g hgb
      map_rel_iff' := Iff.rfl }
  have hEq : (G.induce (S : Set p)).edgeSet.ncard =
      (G'.induce (T : Set V)).edgeSet.ncard := by
    simpa only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using iso.card_edgeFinset_eq
  have hle : H.induce (T : Set V) ≤ G'.induce (T : Set V) := by
    intro x y hadj
    exact hom.map_adj hadj
  have hLe := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle)
  have hEdges : (H.induce (T : Set V)).edgeSet.ncard ≤ 2*t^2 :=
    hLe.trans (hEq ▸ hE)
  have hTc : T.card = 5*t := (Finset.card_map _).trans hS
  refine ⟨T, by omega, ?_⟩
  calc
    _ ≤ 50*(2*t^2) := Nat.mul_le_mul_left _ hEdges
    _ = Fintype.card V ^ 2 := by rw [ht]; ring

theorem frozen_target_of_andrasfai_halves
    (hAndrasfai :
      ∀ (n i : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)),
        2 ≤ i → Nonempty (G.induce (↑W : Set (Fin n)) →g andrasfaiGraph i) →
        ∀ m, W.card = 2*m → ∃ Q ⊆ W, Q.card = m ∧
          50 * (G.induce (↑Q : Set (Fin n))).edgeSet.ncard ≤ (2*m)^2) :
    wishpool_target_prop := by
  intro n G i hi dY dR f hf hd hb
  apply small_borders_of_border_halves n G i dY dR f hf hd hb
  intro W hW m hm
  exact hAndrasfai n i G W hi ⟨VegaSparseHalf.borderHom G hi dY dR f hf W hW⟩ m hm

theorem VegaSparseHalf.frozen_target_of_ten_divisible_andrasfai_halves
    (hTen : ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (i : ℕ),
      2 ≤ i → Nonempty (H →g andrasfaiGraph i) → 10 ∣ Fintype.card V →
      ∃ S : Finset V, 2 * S.card = Fintype.card V ∧
        50 * (H.induce (S : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    wishpool_target_prop := by
  classical
  apply frozen_target_of_andrasfai_halves
  intro n i G W hi hHom m hm
  by_cases h0 : m = 0
  · refine ⟨∅, Finset.empty_subset W, by simp [h0], ?_⟩
    have hEmpty : IsEmpty (↥((∅ : Finset (Fin n)) : Set (Fin n))) :=
      ⟨fun x => Finset.notMem_empty _ x.property⟩
    have hSym : IsEmpty (Sym2 (↥((∅ : Finset (Fin n)) : Set (Fin n)))) := inferInstance
    simp [h0, Set.eq_empty_of_isEmpty]
  obtain ⟨hom⟩ := hHom
  let H : SimpleGraph W := G.induce (W : Set (Fin n))
  let B : SimpleGraph (W × Fin 10) := Erdos128.blowup H 10
  let p : B →g andrasfaiGraph i :=
    { toFun := fun x => hom x.1
      map_rel' := fun h => hom.map_adj h }
  have hcardW : Fintype.card W = 2*m := by simpa using hm
  have hposW : 0 < Fintype.card W := by omega
  have hdiv : 10 ∣ Fintype.card (W × Fin 10) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact dvd_mul_left 10 _
  obtain ⟨S, hS, hE⟩ := hTen _ B i hi ⟨p⟩ hdiv
  obtain ⟨T, hT, he⟩ := VegaSparseHalf.sparse_half_of_balanced_blowup H hposW (by decide) S hS hE
  let Q := T.map (Function.Embedding.subtype (fun v : Fin n => v ∈ W))
  have hsub : Q ⊆ W := by
    intro u huv
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp huv
    exact heq ▸ w.property
  have hQcard : Q.card = m := by
    simp only [Q, Finset.card_map, hT, hcardW]
    omega
  have hQedges : (H.induce (T : Set W)).edgeSet.ncard =
      (G.induce (Q : Set (Fin n))).edgeSet.ncard :=
    VegaSparseHalf.ncard_induced_map G W T
  exact ⟨Q, hsub, hQcard, by rw [hQedges, hcardW] at he; exact he⟩

theorem wishpool_solution : wishpool_target_prop :=
  VegaSparseHalf.frozen_target_of_ten_divisible_andrasfai_halves
    VegaSparseHalf.ten_divisible_andrasfai_halves
