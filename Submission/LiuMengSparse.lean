module

public import Submission.LiuMengMean
public import Submission.LiuMengCounting
public import Submission.LiuMengLayers

@[expose] public section

/-!
# Sparsity in the ordered block construction

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt Lemma 3 of the paper.
For each nonempty thin set we use the first moment estimate to choose a
tail bound. Summing the bounds by cardinality controls all such sets at once.
-/

namespace Erdos1111.LiuMeng

open scoped Classical

/-- The total weight of outcomes violating sparsity is at most a quarter. -/
theorem sparse_bound {r n : ℕ} (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (hr : 0 < r) (hn : 0 < n) (hD : ∀ i j, 1 ≤ D i j)
    (hbig : ∀ i j, 64 ^ 2 * (r : ℝ) ^ 8 ≤ D i j ^ 3)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n) :
    (∑ s : Finset (Ed r n), if ¬Sparse D s then wt p s else 0) ≤ 1 / 4 := by
  let bad (X : Finset (Vtx r n)) (s : Finset (Ed r n)) :=
    X.Nonempty ∧ Thin D X ∧ 3 * X.card ≤ 2 * (arcs X ∩ s).card
  refine (wt_union_bound hp (P := fun s => ¬Sparse D s) bad ?_).trans ?_
  · intro s h
    unfold Sparse at h
    push Not at h
    exact h
  apply layer_budget
  · simp [bad]
  intro X hX
  by_cases hthin : Thin D X
  · simp only [bad, hX, hthin, true_and]
    have hm := Finset.card_pos.mpr hX
    have hm' : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hm
    have hle : (X.card : ℝ) ≤ Fintype.card (Vtx r n) := Nat.cast_le.mpr (Finset.card_le_univ X)
    obtain ⟨t, ht, hcube⟩ := exists_tilt hm' hle
    have hc : t ^ 3 * (X.card : ℝ) ^ 2 = (64 * (r : ℝ) * n) ^ 2 := by
      simpa only [Vtx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc] using hcube
    exact thin_tail hp (arcs X) X.card hm _ t ht hcube (hm'.trans_le hle)
      (mean_le D p X t hr hn hD hbig he hX hthin ht hc)
  · simp only [bad, hthin, false_and, and_false, ite_false, Finset.sum_const_zero]
    positivity

end Erdos1111.LiuMeng
