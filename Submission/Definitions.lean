module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-!
# Erdős Problem 1111: formal statement

The threshold is quantified before the finite vertex type, so it is uniform over all finite
simple graphs.

This module supports the formalization of the weaker case with clique number below 4
and `c = 7` from the following paper.

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.
-/

open Set

namespace Erdos1111

universe u

/-- No edge of `G` has one endpoint in `A` and the other in `B`. -/
def NoCrossEdges {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬G.Adj a b

/-- `G` contains a disjoint anticomplete pair whose two induced graphs both require at least `c`
colours. -/
def HasPair {V : Type u} (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ A B : Set V,
    Disjoint A B ∧ NoCrossEdges G A B ∧
      (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
      (c : ℕ∞) ≤ (G.induce B).chromaticNumber

/-- Threshold `d` proves the assertion of Problem 1111 for parameters `t,c`. -/
def Works (t c d : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (d : ℕ∞) ≤ G.chromaticNumber → G.cliqueNum < t → HasPair G c

/-- The positive assertion in Erdős Problem 1111. -/
def Conjecture : Prop :=
  ∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧ Works.{u} t c d

/-- The clique-number hypothesis agrees with mathlib's `CliqueFree` predicate. -/
theorem cliqueNum_lt_iff_cliqueFree {V : Type*} [Finite V]
    (G : SimpleGraph V) (t : ℕ) :
    G.cliqueNum < t ↔ G.CliqueFree t := by
  constructor
  · intro h S hS
    have hle : t ≤ G.cliqueNum := by
      simpa [hS.card_eq] using hS.isClique.card_le_cliqueNum
    exact (Nat.not_le_of_lt h) hle
  · intro h
    by_contra hn
    have hle : t ≤ G.cliqueNum := Nat.not_lt.mp hn
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hle S hS

end Erdos1111
