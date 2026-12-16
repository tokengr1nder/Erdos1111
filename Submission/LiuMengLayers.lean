module

public import Submission.LiuMengWeights
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Summing the sparse-set failure probabilities

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt §§2–3 of the paper.
We bound the contribution of sets of cardinality `m` by evaluating the
subset generating function at `m / N`, where `N` is the number of vertices.
-/

namespace Erdos1111.LiuMeng

variable {α : Type*} [Fintype α]

private theorem subset_moment [DecidableEq α] (m : ℕ) (hm : 0 < m)
    (hmN : m ≤ Fintype.card α) :
    (∑ X : Finset α, ((m : ℝ) / Fintype.card α) ^ X.card) ≤ 3 ^ m := by
  let z : ℝ := (m : ℝ) / Fintype.card α
  have hz : 0 ≤ z := by unfold z; positivity
  have hN : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (hm.trans_le hmN).ne'
  calc
    _ = ∏ _i : α, (1 + z) := by
      rw [Finset.prod_one_add (f := fun _ : α => z)]
      simp only [Finset.powerset_univ, Finset.prod_const, z]
    _ ≤ Real.exp (∑ _i : α, z) :=
      Real.prod_one_add_le_exp_sum Finset.univ (fun _ => hz)
    _ = Real.exp ((m : ℝ) * 1) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, z, mul_div_cancel₀ _ hN]
    _ ≤ 3 ^ m := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

private theorem sum_geometric_fifth (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 5 : ℝ) ^ (k + 1)) ≤ 1 / 4 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ']
    conv_lhs => lhs; arg 2; ext k; rw [pow_succ]
    rw [← Finset.sum_mul]
    linarith

/-- A size-by-size upper bound with vanishing empty term gives a uniform
quarter budget, including when the vertex type is empty. -/
theorem layer_budget [DecidableEq α] (f : Finset α → ℝ) (hzero : f ∅ = 0)
    (hf : ∀ X : Finset α, X.Nonempty →
      f X ≤ (3 / 64 : ℝ) ^ X.card * ((X.card : ℝ) / Fintype.card α) ^ X.card) :
    (∑ X, f X) ≤ 1 / 4 := by
  let N := Fintype.card α
  let layer (m : ℕ) := ∑ X : Finset α with X.card = m, f X
  have hsum : (∑ X, f X) = ∑ m ∈ Finset.range (N + 1), layer m := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (fun X _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ X))) f
  have h0 : layer 0 = 0 := by
    refine Finset.sum_eq_zero fun X hX => ?_
    rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hX).2, hzero]
  rw [hsum, Finset.sum_range_succ', h0, add_zero]
  refine le_trans (Finset.sum_le_sum ?_) (sum_geometric_fifth N)
  intro k hk
  let m := k + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmN : m ≤ N := Finset.mem_range.mp hk
  let z : ℝ := (m : ℝ) / Fintype.card α
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    layer m ≤ ∑ X : Finset α with X.card = m, (3 / 64 : ℝ) ^ m * z ^ X.card := by
      refine Finset.sum_le_sum fun X hX => ?_
      have heq : X.card = m := (Finset.mem_filter.mp hX).2
      simpa only [heq, z] using hf X (Finset.card_pos.mp (heq.symm ▸ hm))
    _ ≤ ∑ X : Finset α, (3 / 64 : ℝ) ^ m * z ^ X.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (3 / 64 : ℝ) ^ m * ∑ X : Finset α, z ^ X.card := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 / 64 : ℝ) ^ m * 3 ^ m :=
      mul_le_mul_of_nonneg_left (subset_moment m hm hmN) (by positivity)
    _ ≤ (1 / 5 : ℝ) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Erdos1111.LiuMeng
