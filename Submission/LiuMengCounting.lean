module

public import Submission.LiuMengWeights
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite bounds for the sparsity event

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt Lemma 3 using an exponential moment and a generating function
for the size layers in the union bound.
-/

namespace Erdos1111.LiuMeng

open Finset

theorem exists_tilt {m N : ℝ} (hm : 0 < m) (hle : m ≤ N) :
    ∃ t : ℝ, 1 ≤ t ∧ t ^ 3 * m ^ 2 = (64 * N) ^ 2 := by
  have h : 1 ≤ 64 * N / m := (one_le_div hm).mpr (by linarith)
  let a := (64 * N / m) ^ 2
  have ha : 1 ≤ a := one_le_pow₀ h
  refine ⟨a ^ (((3 : ℕ) : ℝ)⁻¹), Real.one_le_rpow ha (by norm_num), ?_⟩
  rw [Real.rpow_inv_natCast_pow (n := 3) (zero_le_one.trans ha) (by decide)]
  dsimp [a]
  field_simp

private theorem exp_nat_le (m : ℕ) : Real.exp m ≤ 3 ^ m := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m
  rwa [← Real.exp_nat_mul, mul_one] at h

/-- A tail threshold of at least 3m/2 pays for an entire cardinality layer. -/
theorem thin_tail {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) (m : ℕ) (hm : 0 < m) (N t : ℝ) (ht : 1 ≤ t)
    (hcube : t ^ 3 * (m : ℝ) ^ 2 = (64 * N) ^ 2)
    (hN : 0 < N) (hmean : t * (∑ i ∈ T, p i) ≤ m) :
    (∑ s : Finset α, if 3 * m ≤ 2 * (T ∩ s).card then wt p s else 0)
      ≤ (3 / 64 : ℝ) ^ m * ((m : ℝ) / N) ^ m := by
  let q := (3 * m + 1) / 2
  have he (s : Finset α) : 3 * m ≤ 2 * (T ∩ s).card ↔ q ≤ (T ∩ s).card := by
    dsimp [q]
    omega
  simp_rw [he]
  have ht0 := zero_lt_one.trans_le ht
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : t ^ 3 = (64 * N / m) ^ 2 := by
    rw [div_pow, eq_div_iff (by positivity)]
    exact hcube
  have hpow : (64 * N / m) ^ m ≤ t ^ q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, mul_comm m 2, pow_mul, ← hc, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ ht (by dsimp [q]; omega)
  have htail := (sum_wt_tail hp T t ht q).trans
    ((Real.exp_le_exp.mpr hmean).trans (exp_nat_le m))
  apply le_of_mul_le_mul_right _ (pow_pos ht0 q)
  apply htail.trans
  calc
    (3 : ℝ) ^ m = (3 / 64 : ℝ) ^ m * ((m : ℝ) / N) ^ m * (64 * N / m) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end Erdos1111.LiuMeng
