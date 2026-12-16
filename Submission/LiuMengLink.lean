module

public import Submission.LiuMengBasic
public import Submission.LiuMengWeights

@[expose] public section

/-!
# Linking the ordered blocks with high probability

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt §§2–3 of the paper.
Any failed link produces an empty rectangle of large total edge probability.
We sum over all ordered pairs of vertex subsets, counting each rectangle
only once regardless of the blocks in which it occurs.
-/

namespace Erdos1111.LiuMeng

open scoped Classical

variable {r n : ℕ}

private theorem rectangle_mass (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (hn : 0 < n) (hD : ∀ i j, 16 * (r : ℝ) ≤ D i j)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n)
    (i j : Fin r) (U V : Finset (Vtx r n))
    (hU : ∀ x ∈ U, x.1 = i) (hV : ∀ y ∈ V, y.1 = j)
    (hu : (n : ℝ) ≤ U.card * D i j) (hv : (n : ℝ) ≤ V.card * D i j) :
    ((r * n : ℕ) : ℝ) * 16 ≤ ∑ e ∈ U ×ˢ V, p e := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ D i j := le_trans (by positivity) (hD i j)
  have hmass := mul_le_mul (mul_le_mul hu hv hn'.le (hn'.le.trans hu)) (hD i j)
    (by positivity) (mul_nonneg (hn'.le.trans hu) (hn'.le.trans hv))
  calc
    _ ≤ (U.card : ℝ) * V.card * (D i j ^ 3 / n) := by
      rw [← mul_div_assoc, le_div_iff₀ hn', Nat.cast_mul]
      convert hmass using 1 <;> ring
    _ = ∑ _e ∈ U ×ˢ V, D i j ^ 3 / n := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun e heUV => ?_
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp heUV
      rw [he, hU _ hx, hV _ hy]

private theorem count_rectangles (hr : 0 < r) (hn : 0 < n) :
    (∑ _ : Finset (Vtx r n) × Finset (Vtx r n),
      Real.exp (-(((r * n : ℕ) : ℝ) * 16))) ≤ 1 / 4 := by
  have hexp : 16 ≤ Real.exp 16 :=
    le_trans (by norm_num : (16 : ℝ) ≤ 16 + 1) (Real.add_one_le_exp 16)
  have hbase : 4 / Real.exp 16 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (Real.exp_pos 16) (by norm_num : (0 : ℝ) < 4), one_mul]
    norm_num
    exact hexp
  calc
    _ = (4 / Real.exp 16) ^ (r * n) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, Real.exp_neg,
        Real.exp_nat_mul, ← div_eq_mul_inv, ← div_pow]
      norm_num
    _ ≤ 4 / Real.exp 16 := pow_le_of_le_one
      (div_nonneg (by norm_num) (Real.exp_pos _).le)
      (hbase.trans (by norm_num)) (Nat.mul_pos hr hn).ne'
    _ ≤ _ := hbase

/-- The total weight of outcomes missing a required link is at most a quarter. -/
theorem link_bound (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (hr : 0 < r) (hn : 0 < n) (hD : ∀ i j, 16 * (r : ℝ) ≤ D i j)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n) :
    (∑ s : Finset (Ed r n), if ¬Linked D s then wt p s else 0) ≤ 1 / 4 := by
  let R := Finset (Vtx r n) × Finset (Vtx r n)
  let rect (b : R) := b.1 ×ˢ b.2
  let a : ℝ := ((r * n : ℕ) : ℝ) * 16
  let bad (b : R) (s : Finset (Ed r n)) :=
    a ≤ (∑ e ∈ rect b, p e) ∧ Disjoint (rect b) s
  refine (wt_union_bound hp (P := fun s => ¬Linked D s) bad ?_).trans
    ((Finset.sum_le_sum ?_).trans (count_rectangles hr hn))
  · intro s h
    unfold Linked at h
    push Not at h
    obtain ⟨i, j, _, U, V, hU, hV, hu, hv, hmiss⟩ := h
    refine ⟨(U, V), rectangle_mass D p hn hD he i j U V hU hV hu hv,
      Finset.disjoint_left.mpr ?_⟩
    intro e heUV
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp heUV
    exact hmiss e.1 hx e.2 hy
  · intro b _
    by_cases hm : a ≤ ∑ e ∈ rect b, p e
    · simp only [bad, hm, true_and]
      exact (sum_wt_miss hp (rect b)).trans (Real.exp_le_exp.mpr (neg_le_neg hm))
    · simp only [bad, hm, false_and, ite_false, Finset.sum_const_zero]
      exact (Real.exp_pos _).le

end Erdos1111.LiuMeng
