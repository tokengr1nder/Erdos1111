module

public import Submission.Definitions

@[expose] public section

/-!
# Universe-polymorphic lower-bound transfer

An explicit finite counterexample normally lives in universe zero, while `Works.{u}` quantifies
over vertex types in an arbitrary universe. This file supplies the graph-isomorphism and
`ULift` transfer needed to use one checked counterexample in every universe.

This module supports the formalization of the weaker case with clique number below 4
and `c = 7` from the following paper.

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.
-/

open Set

namespace Erdos1111

universe u v w

section Iso

variable {V : Type v} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}

/-- NoCrossEdgesness is preserved when both vertex sets are mapped by a graph isomorphism. -/
theorem NoCrossEdges.image_iso (f : G ≃g H) {A B : Set V}
    (h : NoCrossEdges G A B) :
    NoCrossEdges H (f.toEquiv '' A) (f.toEquiv '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact h ha hb (f.map_adj_iff.mp hab)

/-- A graph isomorphism maps every target pair to a target pair. -/
theorem HasPair.image_iso (f : G ≃g H) {c : ℕ} (h : HasPair G c) : HasPair H c := by
  rcases h with ⟨A, B, hdisj, hanti, hA, hB⟩
  refine ⟨f.toEquiv '' A, f.toEquiv '' B,
    Set.disjoint_image_of_injective f.injective hdisj, hanti.image_iso f, ?_, ?_⟩ <;>
    rwa [← SimpleGraph.chromaticNumber_congr (f.induce f.toEquiv.bijOn_image)]

/-- The target-pair predicate is invariant under graph isomorphism. -/
theorem hasPair_congr (f : G ≃g H) {c : ℕ} : HasPair G c ↔ HasPair H c :=
  ⟨HasPair.image_iso f, HasPair.image_iso f.symm⟩

end Iso

section ULift

variable {V : Type v}

/-- Pull a graph back along the canonical equivalence `ULift V ≃ V`. -/
abbrev graphULift (G : SimpleGraph V) : SimpleGraph (ULift.{u} V) :=
  G.comap Equiv.ulift

/-- The lifted graph is canonically isomorphic to the original graph. -/
abbrev graphULiftIso (G : SimpleGraph V) : graphULift.{u} G ≃g G :=
  SimpleGraph.Iso.comap Equiv.ulift G

/-- Lifting the vertex universe does not change chromatic number. -/
theorem chromaticNumber_graphULift (G : SimpleGraph V) :
    (graphULift.{u} G).chromaticNumber = G.chromaticNumber :=
  SimpleGraph.chromaticNumber_congr (graphULiftIso G)

/-- A lifted graph is the ordinary graph-map along the inverse `ULift` equivalence. -/
theorem graphULift_eq_map (G : SimpleGraph V) :
    graphULift.{u} G = G.map Equiv.ulift.symm.toEmbedding :=
  (SimpleGraph.map_symm G Equiv.ulift).symm

/-- Clique-freeness (for a nonempty vertex type) is unchanged by universe lifting. -/
theorem cliqueFree_graphULift_iff [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    (graphULift.{u} G).CliqueFree n ↔ G.CliqueFree n := by
  rw [graphULift_eq_map]
  exact SimpleGraph.cliqueFree_map_iff

/-- The target-pair predicate is unchanged by universe lifting. -/
theorem hasPair_graphULift_iff (G : SimpleGraph V) (c : ℕ) :
    HasPair (graphULift.{u} G) c ↔ HasPair G c :=
  hasPair_congr (graphULiftIso G)

/-- A universe-zero counterexample refutes `Works` in every universe. -/
theorem not_works_of_counterexample_zero
    {V : Type} [Fintype V] [Nonempty V] {t c d : ℕ} (G : SimpleGraph V)
    (hchrom : (d : ℕ∞) ≤ G.chromaticNumber) (hclique : G.cliqueNum < t)
    (hpair : ¬HasPair G c) : ¬Works.{u} t c d := by
  refine fun hw => hpair ((hasPair_graphULift_iff G c).mp
    (hw (ULift.{u} V) (graphULift G) ?_ ?_))
  · rwa [chromaticNumber_graphULift]
  · simpa only [cliqueNum_lt_iff_cliqueFree, cliqueFree_graphULift_iff] using hclique

end ULift

end Erdos1111
