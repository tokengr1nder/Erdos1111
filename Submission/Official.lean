/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Submission.Disproof

@[expose] public section

/-!
# Lean formalization of Liu and Meng’s disproof of Erdős 1111

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

Liu and Meng constructed triangle-free graphs of arbitrarily large girth.
We formalize the weaker case with clique number below 4 and `c = 7`.

The definition and the proposition under the negation are from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/1111.lean#L36-L68).
-/

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- The case of clique number below 4 and `c = 7` suffices to refute the full assertion.

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735. -/
theorem erdos_1111 :
    ¬(∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
            (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := by
  intro h
  refine not_conjecture (fun t c ht hc => ?_)
  obtain ⟨d, hd, hw⟩ := h t c ht hc
  refine ⟨d, hd, ?_⟩
  intro V _ G hχ hω
  obtain ⟨A, B, ⟨hdj, ha⟩, hA, hB⟩ := hw V G hχ ((cliqueNum_lt_iff_cliqueFree G t).mp hω)
  exact ⟨A, B, hdj, fun {a} h₁ {b} h₂ => ha a h₁ b h₂, hA, hB⟩

end Erdos1111
