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
  have hused_mem (y x : V) (hx : x ∈ A) (hyx : G.Adj y x) :
      C ⟨x, hx⟩ ∈ used y := by
    apply Finset.mem_image.mpr
    refine ⟨⟨x, Finset.mem_filter.mpr ⟨hx, hyx⟩⟩, by simp, rfl⟩
  have hmissing (y : V) (hy : y ∈ B) : ∃ c : Fin n, c ∉ used y := by
    have hcard : (used y).card < Fintype.card (Fin n) := by
      calc
        (used y).card ≤ (A.filter (G.Adj y)).attach.card := Finset.card_image_le
        _ = (A.filter (G.Adj y)).card := Finset.card_attach
        _ < n := hdegree y hy
        _ = Fintype.card (Fin n) := by simp
    have hne := (Finset.card_lt_iff_ne_univ (used y)).mp hcard
    by_contra hnone
    apply hne
    ext c
    simp only [Finset.mem_univ, iff_true]
    by_contra hc
    exact hnone ⟨c, hc⟩
  let pick (y : {y : V // y ∈ B}) : Fin n := Classical.choose (hmissing y.1 y.2)
  have hpick (y : {y : V // y ∈ B}) : pick y ∉ used y.1 :=
    Classical.choose_spec (hmissing y.1 y.2)
  let colour : {x : V // x ∈ (A ∪ B : Finset V)} → Fin n := fun x =>
    if hx : x.1 ∈ A then C ⟨x.1, hx⟩
    else pick ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  refine ⟨SimpleGraph.Coloring.mk colour ?_⟩
  intro x y hxy
  by_cases hx : x.1 ∈ A
  · by_cases hy : y.1 ∈ A
    · simp only [colour, dite_eq_left hx, dite_eq_left hy]
      exact C.valid (show (G.induce (A : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)
    · simp only [colour, dite_eq_left hx, dite_eq_right hy]
      intro heq
      apply hpick ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy⟩
      rw [← heq]
      exact hused_mem y.1 x.1 hx (G.adj_symm hxy)
  · by_cases hy : y.1 ∈ A
    · simp only [colour, dite_eq_right hx, dite_eq_left hy]
      intro heq
      apply hpick ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      rw [heq]
      exact hused_mem x.1 y.1 hy hxy
    · exact (hB ((Finset.mem_union.mp x.2).resolve_left hx)
        ((Finset.mem_union.mp y.2).resolve_left hy) (G.ne_of_adj hxy) hxy).elim

/-- Disjoint palettes color the union of two finite induced regions. -/
theorem colorable_induce_union_add
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (m n : ℕ)
    (hA : (G.induce (A : Set V)).Colorable m)
    (hB : (G.induce (B : Set V)).Colorable n) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable (m + n) := by
  classical
  let CA : (G.induce (A : Set V)).Coloring (Fin m) := hA.some
  let CB : (G.induce (B : Set V)).Coloring (Fin n) := hB.some
  let colour (x : {x : V // x ∈ (A ∪ B : Finset V)}) : Sum (Fin m) (Fin n) :=
    if hx : x.1 ∈ A then Sum.inl (CA ⟨x.1, hx⟩)
    else Sum.inr (CB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
  let D : (G.induce ((A ∪ B : Finset V) : Set V)).Coloring (Sum (Fin m) (Fin n)) :=
    SimpleGraph.Coloring.mk colour (by
      intro x y hxy
      by_cases hx : x.1 ∈ A
      · by_cases hy : y.1 ∈ A
        · simp only [colour, dite_eq_left hx, dite_eq_left hy, ne_eq, Sum.inl.injEq]
          exact CA.valid (show (G.induce (A : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)
        · simp [colour, hx, hy]
      · by_cases hy : y.1 ∈ A
        · simp [colour, hx, hy]
        · simp only [colour, dite_eq_right hx, dite_eq_right hy, ne_eq, Sum.inr.injEq]
          exact CB.valid (show (G.induce (B : Set V)).Adj
            ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
            ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy⟩ from hxy))
  simpa using D.colorable

theorem exists_minimum_core
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (c : ℕ)
    (hnot : ¬(G.induce (U : Set V)).Colorable c) :
    ∃ A : Finset V, A ⊆ U ∧ ¬(G.induce (A : Set V)).Colorable c ∧
      ∀ T : Finset V, T ⊆ U → ¬(G.induce (T : Set V)).Colorable c → A.card ≤ T.card := by
  classical
  let bad := U.powerset.filter fun A : Finset V => ¬(G.induce (A : Set V)).Colorable c
  have hbad : bad.Nonempty :=
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hnot⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image bad Finset.card hbad
  have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hAnot : ¬(G.induce (A : Set V)).Colorable c := (Finset.mem_filter.mp hA).2
  have hminimum (T : Finset V) (hTU : T ⊆ U)
      (hT : ¬(G.induce (T : Set V)).Colorable c) : A.card ≤ T.card :=
    hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hT⟩)
  exact ⟨A, hAU, hAnot, hminimum⟩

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
    have hle := hminimum (A.erase v) (Finset.erase_subset v A) hbad
    have hlt := Finset.card_erase_lt_of_mem hv
    omega
  have hcover : A.erase v ∪ {v} = A := by
    ext x
    by_cases hxv : x = v
    · subst x
      simp [hv]
    · simp [hxv]
  by_contra! hlt
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
    intro x hx y hy hne
    exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  have hcol := colorable_induce_union_of_independent_degree_lt G (A.erase v) {v} n
    hind hdelete (by
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact lt_of_le_of_lt (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _))) hlt)
  rw [hcover] at hcol
  exact hnot hcol

end Erdos1111
