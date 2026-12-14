import Target
import EdgeBridge

open Finset

private noncomputable def mark (p : Prop) : ℕ := by
  classical exact if p then 1 else 0

private noncomputable def numberOf {V : Type} [Fintype V] (p : V → Prop) : ℕ :=
  ∑ u, mark (p u)

open Classical in
private theorem numberOf_eq_card {V : Type} [Fintype V] (p : V → Prop) :
    numberOf p = (Finset.univ.filter p).card := by
  simp [numberOf, mark, Finset.sum_boole]

open Classical in
private theorem numberOf_eq_ncard {V : Type} [Fintype V] (p : V → Prop) :
    numberOf p = ({v | p v} : Set V).ncard := by
  have h : (↑(Finset.univ.filter p) : Set V) = {v | p v} := by ext v; simp
  rw [numberOf_eq_card, ← h, Set.ncard_coe_finset]

private theorem adj_iff_forward {dY dR : Bool} {u v : VegaVertex i}
    (hu : VegaAllowed dY dR u) (hv : VegaAllowed dY dR v) :
    VegaAdj dY dR u v ↔ VegaForward u v ∨ VegaForward v u := by
  simp [VegaAdj, hu, hv]

private noncomputable def VegaDegree {n i : ℕ} (dY dR : Bool)
    (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | VegaAdj dY dR v (f u)}.ncard

private noncomputable def VegaClassSize {n i : ℕ}
    (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | f u = v}.ncard

private theorem count_degree (dY dR : Bool) (f : Fin n → VegaVertex i) (v : VegaVertex i) :
    numberOf (fun u => VegaAdj dY dR v (f u)) = VegaDegree dY dR f v :=
  numberOf_eq_ncard _

private theorem count_class (f : Fin n → VegaVertex i) (v : VegaVertex i) :
    numberOf (fun u => f u = v) = VegaClassSize f v :=
  numberOf_eq_ncard _

private theorem count_border (f : Fin n → VegaVertex i) (c : VegaColor) :
    numberOf (fun u => VegaBorderColor (f u) = some c) = VegaBorderSize f c :=
  numberOf_eq_ncard _

private def onX : VegaVertex i → Prop
  | .cycleX _ | .apexY => True
  | _ => False

private def onY : VegaVertex i → Prop
  | .cycleY _ | .apexX => True
  | _ => False

private theorem cycle_local (dY dR : Bool) (c : VegaColor) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    (mark (VegaAdj dY dR (.cycleY c) w) + mark (w = .cycleX c) =
      mark (VegaBorderColor w = some c) + mark (onX w)) ∧
    (mark (VegaAdj dY dR (.cycleX c) w) + mark (w = .cycleY c) =
      mark (VegaBorderColor w = some c) + mark (onY w)) := by
  classical
  have hx : VegaAllowed dY dR (.cycleX c : VegaVertex i) := trivial
  have hy : VegaAllowed dY dR (.cycleY c : VegaVertex i) := trivial
  simp only [adj_iff_forward hx hw, adj_iff_forward hy hw]
  cases c <;> cases w <;> simp [VegaForward, VegaBorderColor, onX, onY, mark]
  all_goals
    rename_i c
    cases c <;> decide

private theorem cycle_counts (dY dR : Bool) (f : Fin n → VegaVertex i)
    (hallowed : ∀ u, VegaAllowed dY dR (f u)) (c : VegaColor) :
    (VegaDegree dY dR f (.cycleY c) + VegaClassSize f (.cycleX c) =
      VegaBorderSize f c + numberOf (fun u => onX (f u))) ∧
    (VegaDegree dY dR f (.cycleX c) + VegaClassSize f (.cycleY c) =
      VegaBorderSize f c + numberOf (fun u => onY (f u))) := by
  have hx := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun u _ => (cycle_local dY dR c (f u) (hallowed u)).1)
  have hy := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun u _ => (cycle_local dY dR c (f u) (hallowed u)).2)
  simp only [sum_add_distrib] at hx hy
  change numberOf (fun u => VegaAdj dY dR (.cycleY c) (f u)) +
    numberOf (fun u => f u = .cycleX c) =
    numberOf (fun u => VegaBorderColor (f u) = some c) + numberOf (fun u => onX (f u)) at hx
  change numberOf (fun u => VegaAdj dY dR (.cycleX c) (f u)) +
    numberOf (fun u => f u = .cycleY c) =
    numberOf (fun u => VegaBorderColor (f u) = some c) + numberOf (fun u => onY (f u)) at hy
  exact ⟨by simpa only [count_degree, count_class, count_border] using hx,
    by simpa only [count_degree, count_class, count_border] using hy⟩

private def onSide (side : Bool) (v : VegaVertex i) : Prop :=
  if side then onX v else onY v

private def oppositeCycle (side : Bool) (c : VegaColor) : VegaVertex i :=
  if side then .cycleY c else .cycleX c

private def sameCycle (side : Bool) (c : VegaColor) : VegaVertex i :=
  if side then .cycleX c else .cycleY c

private noncomputable def sideSet (f : Fin n → VegaVertex i) (side : Bool) : Finset (Fin n) := by
  classical
  exact univ.filter fun u => onSide side (f u)

private noncomputable def borderSet (f : Fin n → VegaVertex i) : Finset (Fin n) := by
  classical
  exact univ.filter fun u => (VegaBorderColor (f u)).isSome

private theorem mem_sideSet (f : Fin n → VegaVertex i) (side : Bool) (v : Fin n) :
    v ∈ sideSet f side ↔ onSide side (f v) := by
  classical
  simp [sideSet]

private theorem mem_borderSet (f : Fin n → VegaVertex i) (v : Fin n) :
    v ∈ borderSet f ↔ (VegaBorderColor (f v)).isSome := by
  classical
  simp [borderSet]

private theorem side_card (f : Fin n → VegaVertex i) (side : Bool) :
    (sideSet f side).card = numberOf (fun u => onSide side (f u)) := by
  classical
  rw [numberOf_eq_card]
  rfl

private theorem independentSide (G : SimpleGraph (Fin n)) (dY dR : Bool)
    (f : Fin n → VegaVertex i) (hf : VegaBlowup G dY dR f) (side : Bool) :
    ∀ v ∈ sideSet f side, ∀ w ∈ sideSet f side, ¬G.Adj v w := by
  intro v hv w hw h
  rw [mem_sideSet] at hv hw
  have ha := (hf.2.2 v w).mp h
  cases side <;> cases ev : f v <;> cases ew : f w <;>
    simp_all [onSide, onX, onY, VegaAdj, VegaForward]

private theorem side_border_disjoint (f : Fin n → VegaVertex i) (side : Bool) :
    Disjoint (sideSet f side) (borderSet f) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  rw [mem_sideSet] at hv
  rw [mem_borderSet] at hw
  cases side <;> cases ev : f v <;> simp_all [onSide, onX, onY, VegaBorderColor]

private theorem side_partition (f : Fin n → VegaVertex i) :
    (sideSet f true).card + (sideSet f false).card + (borderSet f).card = n := by
  classical
  have hdis : Disjoint (sideSet f true) (sideSet f false) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    rw [mem_sideSet] at h₁ h₂
    cases e : f v <;> simp_all [onSide, onX, onY]
  have hdisB : Disjoint (sideSet f true ∪ sideSet f false) (borderSet f) := by
    exact Finset.disjoint_union_left.mpr ⟨side_border_disjoint f true, side_border_disjoint f false⟩
  have hcover : sideSet f true ∪ sideSet f false ∪ borderSet f = univ := by
    ext v
    simp only [Finset.mem_union, mem_sideSet, mem_borderSet, Finset.mem_univ, iff_true]
    cases e : f v <;> simp [onSide, onX, onY, VegaBorderColor]
  have hcount := congrArg Finset.card hcover
  simpa only [Finset.card_union_of_disjoint hdisB, Finset.card_union_of_disjoint hdis,
    card_univ, Fintype.card_fin] using hcount

open Classical in
private theorem border_neighbors (G : SimpleGraph (Fin n)) (dY dR : Bool)
    (f : Fin n → VegaVertex i) (hf : VegaBlowup G dY dR f) (side : Bool) (v : Fin n)
    (c : VegaColor) (hv : VegaBorderColor (f v) = some c) :
    ((sideSet f side).filter (G.Adj v)).card = VegaClassSize f (sameCycle side c) := by
  classical
  have heq : (sideSet f side).filter (G.Adj v) =
      univ.filter (fun w => f w = sameCycle side c) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sideSet, hf.2.2,
      adj_iff_forward (hf.1 v) (hf.1 w)]
    cases side <;> cases ev : f v <;> cases ew : f w <;>
      simp_all [onSide, onX, onY, VegaBorderColor, VegaForward, sameCycle]
  rw [heq, VegaClassSize, Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp

private theorem cycle_degree_lower (G : SimpleGraph (Fin n)) (dY dR : Bool)
    (f : Fin n → VegaVertex i) (hf : VegaBlowup G dY dR f)
    (hdeg : ∀ u c, (f u = .cycleX c ∨ f u = .cycleY c) →
      n < 3 * (G.neighborSet u).ncard)
    (side : Bool) (c : VegaColor) : n < 3 * VegaDegree dY dR f (oppositeCycle side c) := by
  have ha : VegaAllowed dY dR (oppositeCycle (i := i) side c) := by cases side <;> trivial
  obtain ⟨u, hu⟩ := hf.2.1 _ ha
  have hset : G.neighborSet u = {w | VegaAdj dY dR (oppositeCycle side c) (f w)} := by
    ext w
    exact hu ▸ hf.2.2 u w
  rw [VegaDegree, ← hset]
  apply hdeg u c
  rw [hu]
  cases side <;> simp [oppositeCycle]

open Classical in
private theorem per_vertex_bound (G : SimpleGraph (Fin n)) (dY dR : Bool)
    (f : Fin n → VegaVertex i) (hf : VegaBlowup G dY dR f)
    (hdeg : ∀ u c, (f u = .cycleX c ∨ f u = .cycleY c) →
      n < 3 * (G.neighborSet u).ncard)
    (hb : ∀ c, 48 * VegaBorderSize f c ≤ 5 * n)
    (side : Bool) (m : ℕ) (hm : (sideSet f side).card + m = n / 2)
    (v : Fin n) (hv : v ∈ borderSet f) :
    48 * ((sideSet f side).filter (G.Adj v)).card + 48 * m ≤ 13 * n := by
  rw [mem_borderSet] at hv
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hv
  rw [border_neighbors G dY dR f hf side v c hc]
  have hlow := cycle_degree_lower G dY dR f hf hdeg side c
  have hbound := hb c
  have hcount := cycle_counts dY dR f hf.1 c
  have heq : VegaDegree dY dR f (oppositeCycle side c) +
      VegaClassSize f (sameCycle side c) = VegaBorderSize f c + (sideSet f side).card := by
    rw [side_card]
    cases side
    · exact hcount.2
    · exact hcount.1
  omega

open Classical in
private noncomputable def inducedEdges (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset ∩ S.sym2

open Classical in
private theorem inducedEdges_card (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (inducedEdges G S).card = (G.induce (↑S : Set (Fin n))).edgeSet.ncard := by
  have he := SimpleGraph.map_edgeFinset_induce (G := G) (s := (↑S : Set (Fin n)))
  have hcard := congrArg Finset.card he
  simp only [Finset.card_map, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at hcard
  simpa [inducedEdges] using hcard.symm

open Classical in
private noncomputable def crossEdges (G : SimpleGraph (Fin n)) (A Q : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  Q.biUnion fun v => (A.filter (G.Adj v)).image fun w => s(v, w)

open Classical in
private theorem cross_card_le (G : SimpleGraph (Fin n)) (A Q : Finset (Fin n)) :
    (crossEdges G A Q).card ≤ ∑ v ∈ Q, (A.filter (G.Adj v)).card := by
  unfold crossEdges
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

open Classical in
private theorem induced_union_bound (G : SimpleGraph (Fin n)) (A Q : Finset (Fin n))
    (hind : ∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w) :
    (G.induce (↑(A ∪ Q) : Set (Fin n))).edgeSet.ncard ≤
      (G.induce (↑Q : Set (Fin n))).edgeSet.ncard + ∑ v ∈ Q, (A.filter (G.Adj v)).card := by
  rw [← inducedEdges_card G (A ∪ Q), ← inducedEdges_card G Q]
  have hcover : inducedEdges G (A ∪ Q) ⊆ inducedEdges G Q ∪ crossEdges G A Q := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      simp only [inducedEdges, Finset.mem_inter, Finset.mk_mem_sym2_iff,
        Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      obtain ⟨ha, hv, hw⟩ := he
      obtain hv | hv := hv
      · obtain hw | hw := hw
        · exact (hind v hv w hw ha).elim
        · right
          rw [crossEdges, Finset.mem_biUnion]
          refine ⟨w, hw, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, ha.symm⟩, ?_⟩⟩
          exact Sym2.eq_swap
      · obtain hw | hw := hw
        · right
          rw [crossEdges, Finset.mem_biUnion]
          exact ⟨v, hv, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, rfl⟩⟩
        · exact Or.inl ⟨ha, hv, hw⟩
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le (inducedEdges G Q) (crossEdges G A Q)).trans
      (Nat.add_le_add_left (cross_card_le G A Q) _))

private theorem independent_has_half (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hind : ∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w) (hcard : n / 2 ≤ A.card) : HasSparseHalf G := by
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨S, hSc, ?_⟩
  have hbot : G.induce (↑S : Set (Fin n)) = ⊥ := by
    ext v w
    exact iff_false_intro (hind v (hS v.property) w (hS w.property))
  simp [hbot]

private theorem edge_arithmetic (m n inside across total : ℕ)
    (hin : 50 * inside ≤ (2*m)^2)
    (hcross : 48 * across + 48*m*m ≤ 13*n*m)
    (he : total ≤ inside + across) : 50 * total ≤ n^2 := by
  have hinQ : (50 : ℚ) * inside ≤ (2*(m : ℚ))^2 := by exact_mod_cast hin
  have hcrossQ : (48 : ℚ) * across + 48*(m : ℚ)*m ≤ 13*(n : ℚ)*m := by exact_mod_cast hcross
  have heQ : (total : ℚ) ≤ inside + across := by exact_mod_cast he
  have hbound : (50 : ℚ) * total ≤ (n : ℚ)^2 := by
    nlinarith only [hinQ, hcrossQ, heQ, sq_nonneg (2208*(m : ℚ)-325*n), sq_nonneg (n : ℚ)]
  exact_mod_cast hbound

theorem small_borders_of_border_halves
    (n : ℕ) (G : SimpleGraph (Fin n)) (i : ℕ) (dY dR : Bool)
    (f : Fin n → VegaVertex i) (hf : VegaBlowup G dY dR f)
    (hdeg : ∀ u c, (f u = .cycleX c ∨ f u = .cycleY c) →
      n < 3 * (G.neighborSet u).ncard)
    (hb : ∀ c, 48 * VegaBorderSize f c ≤ 5 * n)
    (hBorderHalves : ∀ W ⊆ borderSet f, ∀ m, W.card = 2*m →
      ∃ Q ⊆ W, Q.card = m ∧ 50 * (G.induce (↑Q : Set (Fin n))).edgeSet.ncard ≤ (2*m)^2) :
    HasSparseHalf G := by
  classical
  have hcase (side : Bool) (hlarge : (sideSet f (!side)).card ≤ (sideSet f side).card) :
      HasSparseHalf G := by
    let A := sideSet f side
    have hind := independentSide G dY dR f hf side
    by_cases hhalf : n / 2 ≤ A.card
    · exact independent_has_half G A hind hhalf
    have hsum : (sideSet f (!side)).card + A.card + (borderSet f).card = n := by
      have h := side_partition f
      cases side <;> simp_all [A, Nat.add_comm]
    let m := n / 2 - A.card
    have hm : A.card + m = n / 2 := by omega
    change (sideSet f (!side)).card ≤ A.card at hlarge
    have hB : 2*m ≤ (borderSet f).card := by omega
    obtain ⟨W, hW, hWcard⟩ := Finset.exists_subset_card_eq hB
    obtain ⟨Q, hQ, hQcard, hQbound⟩ := hBorderHalves W hW m hWcard
    have hdis : Disjoint A Q := (side_border_disjoint f side).mono_right (hQ.trans hW)
    refine ⟨A ∪ Q, by rw [Finset.card_union_of_disjoint hdis, hQcard, hm], ?_⟩
    have hc : ∀ v ∈ Q, 48 * (A.filter (G.Adj v)).card + 48*m ≤ 13*n := by
      intro v hv
      exact per_vertex_bound G dY dR f hf hdeg hb side m hm v (hW (hQ hv))
    have hcsum := Finset.sum_le_sum hc
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hQcard] at hcsum
    refine edge_arithmetic m n _ _ _ hQbound ?_ (induced_union_bound G A Q hind)
    simp only [Nat.cast_id] at hcsum
    simpa only [Nat.mul_assoc, Nat.mul_comm m n] using hcsum
  by_cases h : (sideSet f false).card ≤ (sideSet f true).card
  · exact hcase true h
  · exact hcase false (by simpa using Nat.le_of_not_ge h)


def andrasfaiGraph (i : ℕ) : SimpleGraph (Fin (3*i-1)) where
  Adj x y :=
    (i + x.val ≤ y.val ∧ y.val < 2*i + x.val) ∨
    (i + y.val ≤ x.val ∧ x.val < 2*i + y.val)
  symm.symm _ _ h := h.elim Or.inr Or.inl
  loopless.irrefl a h := by
    change (i + a.val ≤ a.val ∧ a.val < 2*i + a.val) ∨
      (i + a.val ≤ a.val ∧ a.val < 2*i + a.val) at h
    omega

private def borderIndex (hi : 2 ≤ i) (v : VegaVertex i)
    (hv : (VegaBorderColor v).isSome) : Fin (3*i-1) :=
  match v with
  | .red j => ⟨j.val, by have h := j.isLt; omega⟩
  | .blue j => ⟨i+j.val, by have h := j.isLt; omega⟩
  | .green j => ⟨2*i+j.val, by have h := j.isLt; omega⟩
  | .cycleX _ | .cycleY _ | .apexX | .apexY => by
    simp [VegaBorderColor] at hv

private theorem forward_andrasfai (hi : 2 ≤ i) (u v : VegaVertex i)
    (hu : (VegaBorderColor u).isSome) (hv : (VegaBorderColor v).isSome)
    (hf : VegaForward u v) :
    (andrasfaiGraph i).Adj (borderIndex hi u hu) (borderIndex hi v hv) := by
  cases u <;> cases v
  all_goals
    first
    | exfalso
      simp [VegaBorderColor] at hu
      done
    | exfalso
      simp [VegaBorderColor] at hv
      done
    | simp [VegaForward] at hf
      all_goals simp [andrasfaiGraph, borderIndex]
      all_goals
        rename_i j k
        have hj := j.isLt
        have hk := k.isLt
        omega

def VegaSparseHalf.borderHom (G : SimpleGraph (Fin n)) (hi : 2 ≤ i) (dY dR : Bool)
    (f : Fin n → VegaVertex i) (hf : VegaBlowup G dY dR f)
    (W : Finset (Fin n)) (hW : W ⊆ borderSet f) :
    G.induce (↑W : Set (Fin n)) →g andrasfaiGraph i where
  toFun u := borderIndex hi (f u) ((mem_borderSet f u).mp (hW u.property))
  map_rel' := by
    intro u v hadj
    have hu := (mem_borderSet f u).mp (hW u.property)
    have hv := (mem_borderSet f v).mp (hW v.property)
    have ha := (hf.2.2 u v).mp hadj
    change (andrasfaiGraph i).Adj (borderIndex hi (f u) hu) (borderIndex hi (f v) hv)
    exact ha.2.2.elim (forward_andrasfai hi _ _ hu hv)
      (fun h => (forward_andrasfai hi _ _ hv hu h).symm)

private def circleScale (n : ℕ) : ℤ := 4 * ((n : ℤ) + 1)

def andrasfaiPeriod (n i : ℕ) : ℤ := circleScale n * (3 * (i : ℤ) - 1)

def andrasfaiPosition (label : Fin n → Fin (3*i-1)) (v : Fin n) : ℤ :=
  circleScale n * (label v).val + v.val

theorem andrasfaiPosition_injective (label : Fin n → Fin (3*i-1)) :
    Function.Injective (andrasfaiPosition label) := by
  intro v w hvw
  have hres (u : Fin n) : andrasfaiPosition label u % circleScale n = (u.val : ℤ) := by
    have hu := u.isLt
    have huZ : (u.val : ℤ) < n := by exact_mod_cast hu
    have hb : (u.val : ℤ) < circleScale n := by unfold circleScale; omega
    rw [andrasfaiPosition, Int.add_emod, Int.mul_emod_right, zero_add]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hb,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hb]
  have hv := congrArg (fun x : ℤ => x % circleScale n) hvw
  rw [hres v, hres w] at hv
  exact Fin.ext (by exact_mod_cast hv)

theorem andrasfaiPosition_in_period (hi : 2 ≤ i) (label : Fin n → Fin (3*i-1))
    (v : Fin n) : 0 ≤ andrasfaiPosition label v ∧ andrasfaiPosition label v < andrasfaiPeriod n i := by
  have hlabel : ((label v).val : ℤ) < 3*(i : ℤ)-1 := by
    have hb := (label v).isLt
    omega
  have hv : (v.val : ℤ) < n := by exact_mod_cast v.isLt
  have hs : 0 ≤ circleScale n := by unfold circleScale; omega
  have hstep := mul_le_mul_of_nonneg_left
    (show ((label v).val : ℤ) + 1 ≤ 3*(i : ℤ)-1 by omega) hs
  unfold andrasfaiPosition andrasfaiPeriod
  refine ⟨add_nonneg (mul_nonneg hs (Int.natCast_nonneg _)) (Int.natCast_nonneg _), ?_⟩
  have hwidth : (n : ℤ) < circleScale n := by unfold circleScale; omega
  linarith

theorem andrasfaiPosition_forward_iff (label : Fin n → Fin (3*i-1)) (u v : Fin n) :
    let δ := andrasfaiPosition label v - andrasfaiPosition label u
    (andrasfaiPeriod n i < 3*δ ∧ 3*δ < 2*andrasfaiPeriod n i) ↔
      (i + (label u).val ≤ (label v).val ∧ (label v).val < 2*i + (label u).val) := by
  let B := circleScale n
  let difference : ℤ := ((label v).val : ℤ) - (label u).val
  let offset : ℤ := (v.val : ℤ) - u.val
  have hu : (u.val : ℤ) < n := by exact_mod_cast u.isLt
  have hv : (v.val : ℤ) < n := by exact_mod_cast v.isLt
  have hs : 0 ≤ B := by dsimp [B, circleScale]; omega
  have hsmall : -B < 3*offset ∧ 3*offset < B := by
    dsimp [B, offset, circleScale]
    omega
  have hδ : andrasfaiPosition label v - andrasfaiPosition label u = B*difference + offset := by
    unfold andrasfaiPosition
    dsimp [B, difference, offset]
    ring
  dsimp
  rw [hδ]
  change (B*(3*(i : ℤ)-1) < 3*(B*difference+offset) ∧
      3*(B*difference+offset) < 2*(B*(3*(i : ℤ)-1))) ↔ _
  have hlo : B*(3*(i : ℤ)-1) < 3*(B*difference+offset) ↔ (i : ℤ) ≤ difference := by
    constructor
    · intro h
      by_contra! hn
      have hp := mul_le_mul_of_nonneg_left (show difference ≤ (i : ℤ)-1 by omega) hs
      nlinarith [hsmall.2]
    · intro h
      have hp := mul_le_mul_of_nonneg_left h hs
      nlinarith [hsmall.1]
  have hhi : 3*(B*difference+offset) < 2*(B*(3*(i : ℤ)-1)) ↔ difference < 2*(i : ℤ) := by
    constructor
    · intro h
      by_contra! hn
      have hp := mul_le_mul_of_nonneg_left hn hs
      nlinarith [hsmall.1]
    · intro h
      have hp := mul_le_mul_of_nonneg_left (show difference ≤ 2*(i : ℤ)-1 by omega) hs
      nlinarith [hsmall.2]
  rw [hlo, hhi]
  dsimp [difference]
  omega

theorem andrasfai_circle_representation (label : Fin n → Fin (3*i-1)) (u v : Fin n) :
    (andrasfaiGraph i).Adj (label u) (label v) ↔
      let δ := |andrasfaiPosition label v - andrasfaiPosition label u|
      andrasfaiPeriod n i < 3*δ ∧ 3*δ < 2*andrasfaiPeriod n i := by
  have hu := andrasfaiPosition_forward_iff label u v
  have hv := andrasfaiPosition_forward_iff label v u
  dsimp only at hu hv
  have hp : 0 ≤ andrasfaiPeriod n i := by
    by_cases hzero : i = 0
    · subst i
      exact Fin.elim0 (label u)
    unfold andrasfaiPeriod circleScale
    exact mul_nonneg (by omega) (by omega)
  change (_ ∨ _) ↔ _
  rw [← hu, ← hv]
  dsimp
  rw [abs_eq_max_neg]
  omega


theorem VegaSparseHalf.ncard_induced_map {V : Type*} [Fintype V]
    (G : SimpleGraph V) (W : Finset V) (T : Finset W) :
    ((G.induce (W : Set V)).induce (T : Set W)).edgeSet.ncard =
      (G.induce ((T.map (Function.Embedding.subtype (fun v => v ∈ W))) : Set V)).edgeSet.ncard := by
  classical
  let f : W ↪ V := Function.Embedding.subtype (fun v => v ∈ W)
  let Q := T.map f
  let g : T → Q := fun x => ⟨f x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  have gb : Function.Bijective g := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply f.injective
      have hval := congrArg (fun q : Q => q.val) h
      change f x.val = f y.val at hval
      exact hval
    · intro y
      obtain ⟨x, hx, hy⟩ := Finset.mem_map.mp y.property
      exact ⟨⟨x,hx⟩, Subtype.ext hy⟩
  let e : ((G.induce (W : Set V)).induce (T : Set W)) ≃g (G.induce (Q : Set V)) :=
    { toEquiv := Equiv.ofBijective g gb
      map_rel_iff' := Iff.rfl }
  change ((G.induce (W : Set V)).induce (T : Set W)).edgeSet.ncard =
    (G.induce (Q : Set V)).edgeSet.ncard
  simpa only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using e.card_edgeFinset_eq
