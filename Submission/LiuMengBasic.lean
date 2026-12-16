module

public import Submission.Definitions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Ordered blocks for a counterexample to Erdős 1111

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt §§2–3 of the paper.
We use a scale D with link threshold n/D and thin threshold n/D^12.
Only sets on which *all* pairs are weak need a sparsity estimate.
-/

namespace Erdos1111.LiuMeng

abbrev Vtx (r n : ℕ) := Fin r × Fin n
abbrev Ed (r n : ℕ) := Vtx r n × Vtx r n

variable {r n : ℕ}

/-- Only the coordinate from the earlier to the later block is read. -/
def graph (s : Finset (Ed r n)) : SimpleGraph (Vtx r n) where
  Adj x y := (x.1 < y.1 ∧ (x,y) ∈ s) ∨ (y.1 < x.1 ∧ (y,x) ∈ s)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; simp⟩

def fiber (X : Finset (Vtx r n)) (i : Fin r) := X.filter fun x => x.1 = i

def arcs (X : Finset (Vtx r n)) := (X ×ˢ X).filter fun e => e.1.1 < e.2.1

def Ordered (D : Fin r → Fin r → ℝ) : Prop :=
  ∀ i j k l, i < j → k < l → (j < l ∨ (j = l ∧ k < i)) → D i j ^ 12 ≤ D k l

def Linked (D : Fin r → Fin r → ℝ) (s : Finset (Ed r n)) : Prop :=
  ∀ i j, i < j → ∀ U V : Finset (Vtx r n),
    (∀ x ∈ U, x.1 = i) → (∀ y ∈ V, y.1 = j) →
    (n : ℝ) ≤ U.card * D i j → (n : ℝ) ≤ V.card * D i j →
    ∃ x ∈ U, ∃ y ∈ V, (x,y) ∈ s

def Thin (D : Fin r → Fin r → ℝ) (X : Finset (Vtx r n)) : Prop :=
  ∀ i j, i < j → (fiber X i).card * D i j ^ 12 ≤ (n : ℝ) ∨
    (fiber X j).card * D i j ^ 12 ≤ (n : ℝ)

def Sparse (D : Fin r → Fin r → ℝ) (s : Finset (Ed r n)) : Prop :=
  ∀ X : Finset (Vtx r n), X.Nonempty → Thin D X → 2 * (arcs X ∩ s).card < 3 * X.card

end Erdos1111.LiuMeng
