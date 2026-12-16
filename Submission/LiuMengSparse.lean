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
  let cost (X : Finset (Vtx r n)) (s : Finset (Ed r n)) :=
    if X.Nonempty ∧ Thin D X then
      if 3 * X.card ≤ 2 * (arcs X ∩ s).card then wt p s else 0
    else 0
  have hnonneg (X : Finset (Vtx r n)) (s : Finset (Ed r n)) : 0 ≤ cost X s := by
    unfold cost
    split_ifs <;> first | exact wt_nonneg hp s | exact le_rfl
  calc
    _ ≤ ∑ s : Finset (Ed r n), ∑ X : Finset (Vtx r n), cost X s := by
      apply Finset.sum_le_sum
      intro s _
      split
      · rename_i h
        unfold Sparse at h
        push Not at h
        obtain ⟨X, hX, hthin, hmany⟩ := h
        calc
          wt p s = cost X s := by
            simp only [cost, ite_eq_left (And.intro hX hthin), ite_eq_left hmany]
          _ ≤ _ := Finset.single_le_sum (fun Y _ => hnonneg Y s) (Finset.mem_univ X)
      · exact Finset.sum_nonneg (fun X _ => hnonneg X s)
    _ = ∑ X : Finset (Vtx r n), ∑ s : Finset (Ed r n), cost X s := Finset.sum_comm
    _ ≤ 1 / 4 := by
      apply layer_budget
      · simp [cost]
      intro X hX
      by_cases hthin : Thin D X
      · simp only [cost, ite_eq_left (And.intro hX hthin)]
        have hm := Finset.card_pos.mpr hX
        have hm' : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hm
        have hle : (X.card : ℝ) ≤ Fintype.card (Vtx r n) :=
          Nat.cast_le.mpr (Finset.card_le_univ X)
        obtain ⟨t, ht, hcube⟩ := exists_tilt hm' hle
        have hc : t ^ 3 * (X.card : ℝ) ^ 2 = (64 * (r : ℝ) * n) ^ 2 := by
          simpa only [Vtx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
            using hcube
        exact thin_tail hp (arcs X) X.card hm _ t ht hcube (hm'.trans_le hle)
          (mean_le D p X t hr hn hD hbig he hX hthin ht hc)
      · simp only [cost, hthin, and_false, ite_false, Finset.sum_const_zero]
        positivity

end Erdos1111.LiuMeng
