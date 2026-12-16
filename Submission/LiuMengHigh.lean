module

public import Submission.LiuMengBasic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Chromatic lower bound for the ordered blocks

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt §3 of the paper.
Here we keep every vertex of every block. A color occurring most often in
one block cannot also occur most often in another when the number of colors
is smaller than the number of blocks.
-/

namespace Erdos1111.LiuMeng

variable {r n : ℕ}

private theorem large_color_class {d : ℕ} [Nonempty (Fin d)]
    (f : Vtx r n → Fin d) (i : Fin r) :
    ∃ (c : Fin d) (U : Finset (Vtx r n)),
      (∀ x ∈ U, x.1 = i ∧ f x = c) ∧ n ≤ U.card * d := by
  let B : Finset (Vtx r n) := {i} ×ˢ Finset.univ
  let U (c : Fin d) := B.filter fun x => f x = c
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (U c).card) Finset.univ_nonempty
  refine ⟨c, U c, ?_, ?_⟩
  · simp [U, B]
  · calc
      n = B.card := by simp [B]
      _ = ∑ j, (U j).card := Finset.card_eq_sum_card_fiberwise
        (f := f) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _j : Fin d, (U c).card := Finset.sum_le_sum hc
      _ = (U c).card * d := by simp [Nat.mul_comm]

/-- Linking large sets across each pair of blocks forces at least `r` colors. -/
theorem high {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hn : 0 < n) (hD : ∀ i j, (r : ℝ) ≤ D i j) (hL : Linked D s) :
    (r : ℕ∞) ≤ (graph s).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  rintro d ⟨C⟩
  by_contra! hd
  let : Nonempty (Fin d) := ⟨C (⟨0, by omega⟩, ⟨0, hn⟩)⟩
  choose c U hU hsize using large_color_class (r := r) (n := n) (fun x => C x)
  have big (i j b : Fin r) : (n : ℝ) ≤ (U b).card * D i j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD i j) (Nat.cast_nonneg _))
    exact_mod_cast (hsize b).trans (Nat.mul_le_mul_left _ hd.le)
  have sep (i j : Fin r) (hij : i < j) : c i ≠ c j := by
    obtain ⟨x, hx, y, hy, he⟩ := hL i j hij (U i) (U j)
      (fun z hz => (hU i z hz).1) (fun z hz => (hU j z hz).1)
      (big i j i) (big i j j)
    have hxy : (graph s).Adj x y :=
      Or.inl ⟨by rw [(hU i x hx).1, (hU j y hy).1]; exact hij, he⟩
    exact fun h => C.valid hxy ((hU i x hx).2.trans (h.trans (hU j y hy).2.symm))
  apply hd.not_ge
  suffices h : Function.Injective c by simpa using Fintype.card_le_of_injective c h
  exact fun i j h => le_antisymm (le_of_not_gt fun e => sep j i e h.symm)
    (le_of_not_gt fun e => sep i j e h)

end Erdos1111.LiuMeng
