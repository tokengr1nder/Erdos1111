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
  let B := (Finset.univ : Finset (Fin n)).image (fun j => (i, j))
  have hb : B.card = n := by
    rw [Finset.card_image_of_injective _ (by intro a b he; exact (Prod.mk.inj he).2)]
    exact Finset.card_univ.trans (Fintype.card_fin n)
  let U (c : Fin d) := B.filter fun x => f x = c
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (U c).card) Finset.univ_nonempty
  refine ⟨c, U c, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxB, hfx⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
    exact ⟨rfl, hfx⟩
  · calc
      n = B.card := hb.symm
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
    have h : n ≤ (U b).card * r :=
      (hsize b).trans (Nat.mul_le_mul_left _ hd.le)
    exact le_trans (by exact_mod_cast h : (n : ℝ) ≤ (U b).card * (r : ℝ))
      (mul_le_mul_of_nonneg_left (hD i j) (Nat.cast_nonneg _))
  have sep (i j : Fin r) (hij : i < j) : c i ≠ c j := by
    obtain ⟨x, hx, y, hy, he⟩ := hL i j hij (U i) (U j)
      (fun z hz => (hU i z hz).1) (fun z hz => (hU j z hz).1)
      (big i j i) (big i j j)
    have hxy : (graph s).Adj x y :=
      Or.inl ⟨by rw [(hU i x hx).1, (hU j y hy).1]; exact hij, he⟩
    exact fun h => C.valid hxy ((hU i x hx).2.trans (h.trans (hU j y hy).2.symm))
  have inj : Function.Injective c := by
    intro i j h
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact (sep i j hlt h).elim
    · exact hEq
    · exact (sep j i hgt h.symm).elim
  have h := Fintype.card_le_of_injective c inj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact hd.not_ge h

end Erdos1111.LiuMeng
