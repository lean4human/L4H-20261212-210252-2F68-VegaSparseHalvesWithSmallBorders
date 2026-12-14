import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Erdos128.BlowupAndPipage

open scoped BigOperators

namespace VegaSparseHalf

theorem edgeWeight_unit_eq_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Erdos128.edgeWeight G (fun _ => 1) = (G.edgeSet.ncard : ℝ) := by
  have hcount (u : V) :
      (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
    rw [← Finset.sum_filter]
    simp [SimpleGraph.degree, G.neighborFinset_eq_filter]
  have hdegrees :
      (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hedges : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  unfold Erdos128.edgeWeight
  simp only [one_mul, hcount, hdegrees, hedges]
  ring

theorem inducedEdgeCount_eq_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Erdos128.inducedEdgeCount G S = ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
  let H : SimpleGraph S := G.induce (S : Set V)
  change Erdos128.inducedEdgeCount G S = (H.edgeSet.ncard : ℝ)
  rw [← edgeWeight_unit_eq_edges H]
  unfold Erdos128.inducedEdgeCount Erdos128.edgeWeight
  congr 1
  simp only [one_mul]
  simp only [H, SimpleGraph.induce_adj]
  rw [Finset.sum_coe_sort S (fun u : V => ∑ v : S, if G.Adj u v then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Finset.sum_coe_sort S (fun v : V => if G.Adj u v then (1 : ℝ) else 0)).symm

theorem sparse_half_of_fractional {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (μ : Fin n → ℝ)
    (hμ : Erdos128.IsFractionalHalf μ)
    (hbound : 50 * Erdos128.edgeWeight G μ ≤ (n : ℝ)^2) :
    ∃ S : Finset (Fin n), S.card = n / 2 ∧
      50 * (G.induce (S : Set (Fin n))).edgeSet.ncard ≤ n^2 := by
  obtain ⟨S, hcard, hcost⟩ := Erdos128.pipage_rounding_exists_half_subset G hμ
  refine ⟨S, by simpa using hcard, ?_⟩
  rw [inducedEdgeCount_eq_ncard] at hcost
  have hreal : (50 : ℝ) * ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) ≤ (n : ℝ)^2 := by
    exact (mul_le_mul_of_nonneg_left hcost (by norm_num)).trans hbound
  exact_mod_cast hreal

theorem sparse_half_of_balanced_blowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 0 < Fintype.card V)
    {m : ℕ} (hm : 0 < m) (S : Finset (V × Fin m))
    (hcard : 2 * S.card = Fintype.card (V × Fin m))
    (hbound : 50 * (( (Erdos128.blowup G m).induce
      (S : Set (V × Fin m))).edgeSet.ncard) ≤ (Fintype.card (V × Fin m))^2) :
    ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  let B := Erdos128.blowup G m
  let μ : V × Fin m → ℝ := fun u => if u ∈ S then 1 else 0
  have hμ : Erdos128.IsFractionalHalf μ := by
    constructor
    · intro u
      by_cases hu : u ∈ S <;> simp [μ, hu]
    · unfold μ
      rw [← Finset.sum_filter]
      have hS : Finset.univ.filter (fun u => u ∈ S) = S := by
        ext v
        simp
      rw [hS]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : 2 * (S.card : ℝ) = (Fintype.card (V × Fin m) : ℝ) := by
        exact_mod_cast hcard
      linarith
  have hcost : 50 * Erdos128.edgeWeight B μ ≤ (Fintype.card (V × Fin m) : ℝ)^2 := by
    unfold μ
    rw [Erdos128.edgeWeight_indicator, inducedEdgeCount_eq_ncard]
    exact_mod_cast hbound
  have hcardB : 0 < Fintype.card (V × Fin m) := by
    simpa [Fintype.card_prod] using Nat.mul_pos hV hm
  have hnonzero : (0 : ℝ) < (Fintype.card (V × Fin m) : ℝ)^2 := by
    exact sq_pos_of_pos (Nat.cast_pos.mpr hcardB)
  have hnormal : Erdos128.HasSparseHalfBound B (1/50) := by
    refine ⟨μ, hμ, ?_⟩
    unfold Erdos128.normEdgeWeight
    apply (div_le_iff₀ hnonzero).2
    linarith
  have hG : Erdos128.HasSparseHalfBound G (1/50) :=
    (Erdos128.blowup_hasSparseHalfBound_iff G hm (1/50)).mp hnormal
  obtain ⟨T, hT, hE⟩ := Erdos128.exists_sparse_half_subset G hG
  refine ⟨T, hT, ?_⟩
  rw [inducedEdgeCount_eq_ncard] at hE
  have hE' : (50 : ℝ) * ((G.induce (T : Set V)).edgeSet.ncard : ℝ) ≤
      (Fintype.card V : ℝ)^2 := by linarith
  exact_mod_cast hE'

end VegaSparseHalf
