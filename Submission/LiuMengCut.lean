module

public import Submission.LiuMengBasic
public import Submission.Coloring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section

/-!
# The ordered cut in the Liu–Meng construction

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt Lemma 2 using only the sparsity hypothesis for sets on which
every pair is weak. A set of chromatic number at least
seven must contain two strong block pairs in succession. Comparing the two
cuts of two such sets gives a link between them.
-/

namespace Erdos1111.LiuMeng

variable {r n : ℕ}

private theorem degree_count_le (s : Finset (Ed r n)) (X : Finset (Vtx r n))
    [DecidableRel (graph s).Adj] :
    (∑ x ∈ X, (X.filter ((graph s).Adj x)).card) ≤ 2 * (arcs X ∩ s).card := by
  classical
  let F := arcs X ∩ s
  let E := (X ×ˢ X).filter fun e => (graph s).Adj e.1 e.2
  have heq : E.card = ∑ x ∈ X, (X.filter ((graph s).Adj x)).card := by
    simp only [E, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have hsub : E ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨x, y⟩ h
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rcases hadj with ⟨hlt, hs⟩ | ⟨hlt, hs⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hxy, hlt⟩, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩, hs⟩, rfl⟩)
  rw [← heq, two_mul]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

private def StrongPair (D : Fin r → Fin r → ℝ) (X : Finset (Vtx r n)) (i j : Fin r) : Prop :=
  i < j ∧ (n : ℝ) < (fiber X i).card * D i j ^ 12 ∧
    (n : ℝ) < (fiber X j).card * D i j ^ 12

private theorem strong_of_not_thin {D : Fin r → Fin r → ℝ} {X : Finset (Vtx r n)}
    (h : ¬Thin D X) : ∃ i j, StrongPair D X i j := by
  unfold Thin at h
  push Not at h
  exact h

private theorem strong_mono {D : Fin r → Fin r → ℝ} {X Y : Finset (Vtx r n)}
    {i j : Fin r} (hXY : X ⊆ Y) (h : StrongPair D X i j) : StrongPair D Y i j := by
  have hle (k : Fin r) : ((fiber X k).card : ℝ) ≤ (fiber Y k).card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hXY))
  have hp : 0 ≤ D i j ^ 12 := (show Even 12 from ⟨6, rfl⟩).pow_nonneg _
  exact ⟨h.1, h.2.1.trans_le (mul_le_mul_of_nonneg_right (hle i) hp),
    h.2.2.trans_le (mul_le_mul_of_nonneg_right (hle j) hp)⟩

private theorem colorable_of_thin {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hS : Sparse D s) {X : Finset (Vtx r n)} (hX : Thin D X) :
    ((graph s).induce (X : Set _)).Colorable 3 := by
  classical
  by_contra hnot
  obtain ⟨Q, hQX, hQnot, hQmin⟩ :=
    exists_minimum_core (graph s) X 3 hnot
  have hQ : Q.Nonempty := by
    by_contra he
    apply hQnot
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.coe_empty]
    exact SimpleGraph.Colorable.of_isEmpty _
  have hthin : Thin D Q := by
    by_contra h
    obtain ⟨i, j, hij⟩ := strong_of_not_thin h
    obtain ⟨hlt, hi, hj⟩ := strong_mono hQX hij
    exact (hX i j hlt).elim (not_le.mpr hi) (not_le.mpr hj)
  have hdeg : ∀ v ∈ Q, 3 ≤ (Q.filter ((graph s).Adj v)).card :=
    le_neighbor_card_of_restricted_minimum_cardinality_core (graph s) Q 3 hQnot
      (fun T hT => hQmin T (hT.trans hQX))
  have hsum : 3 * Q.card ≤ ∑ v ∈ Q, (Q.filter ((graph s).Adj v)).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hdeg
  exact (not_le.mpr (hS Q hQ hthin)) (hsum.trans (degree_count_le s Q))

private theorem mem_block_of_large {X : Finset (Vtx r n)} {i : Fin r} {d : ℝ}
    (h : (n : ℝ) < (fiber X i).card * d) : ∃ x ∈ X, x.1 = i := by
  have hpos : 0 < (fiber X i).card := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, zero_mul] at h
    exact (not_lt.mpr (Nat.cast_nonneg n)) h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, Finset.mem_filter.mp hx⟩

private theorem two_strong_pairs {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hS : Sparse D s) (X : Finset (Vtx r n))
    (hX : ¬((graph s).induce (X : Set _)).Colorable 6) :
    ∃ i j k l, StrongPair D X i j ∧ j ≤ k ∧ StrongPair D X k l := by
  classical
  have hth : ¬Thin D X := fun h => hX ((colorable_of_thin hS h).mono (by decide))
  let P := Finset.univ.filter fun j => ∃ i, StrongPair D X i j
  have hP : P.Nonempty := by
    obtain ⟨i, j, hij⟩ := strong_of_not_thin hth
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij⟩⟩
  let j := P.min' hP
  obtain ⟨i, hij⟩ := (Finset.mem_filter.mp (P.min'_mem hP)).2
  let L := X.filter fun x => x.1 < j
  have hL : Thin D L := by
    by_contra h
    obtain ⟨k, l, hkl⟩ := strong_of_not_thin h
    obtain ⟨x, hx, hxl⟩ := mem_block_of_large hkl.2.2
    have hlj : l < j := hxl ▸ (show x.1 < j from (Finset.mem_filter.mp hx).2)
    have hl : l ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, k, strong_mono (Finset.filter_subset _ _) hkl⟩
    exact (not_le.mpr hlj) (P.min'_le _ hl)
  have hR : ¬Thin D (X \ L) := by
    intro h
    have hcol := colorable_induce_union_add (graph s) L (X \ L) 3 3
      (colorable_of_thin hS hL) (colorable_of_thin hS h)
    rw [Finset.union_sdiff_of_subset (show L ⊆ X from Finset.filter_subset _ _)] at hcol
    exact hX hcol
  obtain ⟨k, l, hkl⟩ := strong_of_not_thin hR
  obtain ⟨x, hx, hxk⟩ := mem_block_of_large hkl.2.1
  obtain ⟨hxX, hxL⟩ := Finset.mem_sdiff.mp hx
  have hjk : j ≤ k := le_of_not_gt fun hkj =>
    hxL (Finset.mem_filter.mpr ⟨hxX, hxk.symm ▸ hkj⟩)
  exact ⟨i, j, k, l, hij, hjk, strong_mono Finset.sdiff_subset hkl⟩

private theorem link_of_separated_pairs
    {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)} (hO : Ordered D) (hL : Linked D s)
    {A B : Finset (Vtx r n)} (hab : NoCrossEdges (graph s) (A : Set _) (B : Set _))
    {i j k l : Fin r} (hij : StrongPair D A i j) (hjk : j ≤ k) (hkl : StrongPair D B k l) :
    False := by
  have hik := hij.1.trans_le hjk
  have hjl := hjk.trans_lt hkl.1
  have hil := hik.trans hkl.1
  have hua : (n : ℝ) ≤ (fiber A i).card * D i l :=
    hij.2.1.le.trans (mul_le_mul_of_nonneg_left (hO i j i l hij.1 hil (.inl hjl))
      (Nat.cast_nonneg _))
  have hvb : (n : ℝ) ≤ (fiber B l).card * D i l :=
    hkl.2.2.le.trans (mul_le_mul_of_nonneg_left (hO k l i l hkl.1 hil (.inr ⟨rfl, hik⟩))
      (Nat.cast_nonneg _))
  obtain ⟨x, hx, y, hy, hxy⟩ := hL i l hil (fiber A i) (fiber B l)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) hua hvb
  obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyB, hyl⟩ := Finset.mem_filter.mp hy
  have hlt : x.1 < y.1 := by rw [hxi, hyl]; exact hil
  exact hab hxA hyB (Or.inl ⟨hlt, hxy⟩)

/-- In a graph satisfying the ordered block conditions of Liu and Meng,
every two induced subgraphs of chromatic number at least seven have a
cross edge, even if their vertex sets overlap. -/
theorem noPair_of_good {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hO : Ordered D) (hL : Linked D s) (hS : Sparse D s) : ¬HasPair (graph s) 7 := by
  classical
  rintro ⟨A, B, _, hab, hA, hB⟩
  have high (X : Set (Vtx r n)) (h : (7 : ℕ∞) ≤ ((graph s).induce X).chromaticNumber) :
      ¬((graph s).induce (X.toFinset : Set _)).Colorable 6 := by
    rw [Set.coe_toFinset]
    intro hc
    have hle : (7 : ℕ∞) ≤ (6 : ℕ∞) := h.trans hc.chromaticNumber_le
    exact (by decide : ¬(7 : ℕ∞) ≤ (6 : ℕ∞)) hle
  obtain ⟨i, j, k, l, hij, hjk, hkl⟩ := two_strong_pairs hS A.toFinset (high A hA)
  obtain ⟨u, v, w, z, huv, hvw, hwz⟩ := two_strong_pairs hS B.toFinset (high B hB)
  have hab' : NoCrossEdges (graph s) (A.toFinset : Set _) (B.toFinset : Set _) := by
    simpa only [Set.coe_toFinset] using hab
  rcases le_total j v with hjv | hvj
  · exact link_of_separated_pairs hO hL hab' hij (hjv.trans hvw) hwz
  · have hba : NoCrossEdges (graph s) (B.toFinset : Set _) (A.toFinset : Set _) := by
      intro _ hb _ ha h
      exact hab' ha hb h.symm
    exact link_of_separated_pairs hO hL hba huv (hvj.trans hjk) hkl

end Erdos1111.LiuMeng
