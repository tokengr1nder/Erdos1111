module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Coloring finite vertex sets and extracting minimal obstructions

This module supports the formalization of the weaker case with clique number below 4
and `c = 7` from the following paper.

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.
-/

namespace Erdos1111

universe u

private def colorUnion {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) {α : Type} (a : ↥(A : Set V) → α) (b : ↥(B : Set V) → α)
    (ha : ∀ x y : (A : Set V), G.Adj x.val y.val → a x ≠ a y)
    (hb : ∀ x y : (B : Set V), G.Adj x.val y.val → b x ≠ b y)
    (hab : ∀ (x : (A : Set V)) (y : (B : Set V)), G.Adj x.val y.val → a x ≠ b y) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Coloring α := by
  refine SimpleGraph.Coloring.mk (fun x => if hx : x.1 ∈ A then a ⟨x.1, hx⟩
    else b ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) ?_
  intro x y h
  by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A <;> simp only [hx, hy, ↓reduceDIte]
  · exact ha _ _ h
  · exact hab _ _ h
  · exact (hab ⟨y.1, hy⟩ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ h.symm).symm
  · exact hb _ _ h

/-- An independent finite extension can be colored using the existing palette when each
new vertex sees fewer vertices of the old set than there are colors. -/
theorem colorable_induce_union_of_independent_degree_lt
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (n : ℕ)
    (hB : G.IsIndepSet (B : Set V))
    (hA : (G.induce (A : Set V)).Colorable n)
    (hdegree : ∀ y ∈ B, (A.filter (G.Adj y)).card < n) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable n := by
  classical
  let C : (G.induce (A : Set V)).Coloring (Fin n) := hA.some
  let used (y : V) : Finset (Fin n) :=
    (A.filter (G.Adj y)).attach.image fun z =>
      C ⟨z.1, (Finset.mem_filter.mp z.2).1⟩
  have hmissing (y : (B : Set V)) : ∃ c : Fin n, c ∉ used y := by
    have hcard : (used y).card < (Finset.univ : Finset (Fin n)).card := by
      apply lt_of_le_of_lt Finset.card_image_le
      simpa only [Finset.card_attach, Finset.card_univ, Fintype.card_fin] using hdegree y y.2
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨c, hc⟩
  obtain ⟨pick, hpick⟩ := Classical.axiomOfChoice hmissing
  refine ⟨colorUnion G A B C pick (fun x y h => C.valid (v := x) (w := y) h)
    (fun x y h => (hB x.2 y.2 (G.ne_of_adj h) h).elim) ?_⟩
  intro x y h heq
  apply hpick y
  rw [← heq]
  exact Finset.mem_image.mpr
    ⟨⟨x.1, Finset.mem_filter.mpr ⟨x.2, G.adj_symm h⟩⟩, by simp, rfl⟩

/-- Disjoint palettes color the union of two finite induced regions. -/
theorem colorable_induce_union_add
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (m n : ℕ)
    (hA : (G.induce (A : Set V)).Colorable m)
    (hB : (G.induce (B : Set V)).Colorable n) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable (m + n) := by
  let D := colorUnion G A B (α := Sum (Fin m) (Fin n))
    (fun x => .inl (hA.some x)) (fun y => .inr (hB.some y))
    (fun x y h e => hA.some.valid (v := x) (w := y) h (Sum.inl.inj e))
    (fun x y h e => hB.some.valid (v := x) (w := y) h (Sum.inr.inj e))
    (fun _ _ _ e => nomatch e)
  simpa using D.colorable

theorem exists_minimum_core
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (c : ℕ)
    (hnot : ¬(G.induce (U : Set V)).Colorable c) :
    ∃ A : Finset V, A ⊆ U ∧ ¬(G.induce (A : Set V)).Colorable c ∧
      ∀ T : Finset V, T ⊆ U → ¬(G.induce (T : Set V)).Colorable c → A.card ≤ T.card := by
  classical
  let bad := U.powerset.filter fun A : Finset V => ¬(G.induce (A : Set V)).Colorable c
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image bad Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hnot⟩⟩
  obtain ⟨hAU, hAnot⟩ := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hAU, hAnot, fun T hTU hT =>
    hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hT⟩)⟩

/-- To bound degrees inside the core, cardinality minimality is needed only
against induced subsets of that core. The palette-zero case is included. -/
theorem le_neighbor_card_of_restricted_minimum_cardinality_core
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (n : ℕ) (hnot : ¬(G.induce (A : Set V)).Colorable n)
    (hminimum : ∀ K : Finset V, K ⊆ A →
      ¬(G.induce (K : Set V)).Colorable n → A.card ≤ K.card)
    (v : V) (hv : v ∈ A) : n ≤ (A.filter (G.Adj v)).card := by
  classical
  have hdelete : (G.induce ((A.erase v : Finset V) : Set V)).Colorable n := by
    by_contra hbad
    exact (Finset.card_erase_lt_of_mem hv).not_ge
      (hminimum _ (Finset.erase_subset _ _) hbad)
  by_contra! hlt
  apply hnot
  rw [← Finset.insert_erase hv, ← Finset.union_singleton]
  refine colorable_induce_union_of_independent_degree_lt G _ _ _ ?_ hdelete ?_
  · rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _
  · intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact lt_of_le_of_lt (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.erase_subset _ _))) hlt

end Erdos1111
