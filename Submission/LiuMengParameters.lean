module

public import Submission.LiuMengBasic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Choosing the scales in the ordered block construction

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt §§2–3 of the paper.
The pairs are ordered by increasing second index, breaking ties by decreasing
first index. At each step the scale is raised to the twelfth power. We choose
the common block size only after fixing all these scales.
-/

namespace Erdos1111.LiuMeng

private def rank {r : ℕ} (i j : Fin r) : ℕ := j.val * r + (r - 1 - i.val)

private theorem rank_lt {r : ℕ} {i j k l : Fin r}
    (h : j < l ∨ (j = l ∧ k < i)) : rank i j < rank k l := by
  unfold rank
  rcases h with hjl | ⟨rfl, hki⟩
  · have hm := Nat.mul_le_mul_right r (show j.val + 1 ≤ l.val from hjl)
    rw [Nat.succ_mul] at hm
    omega
  · omega

/-- A choice satisfying the linking, sparsity and clique estimates at once. -/
theorem parameters (r : ℕ) (hr : 0 < r) :
    ∃ (n : ℕ) (M : ℝ) (D : Fin r → Fin r → ℝ),
      0 < n ∧ 1 ≤ M ∧ M ≤ n ∧ 4 * (r : ℝ)^4 * M^6 ≤ (n : ℝ)^2 ∧ Ordered D ∧
      (∀ i j, 16 * (r : ℝ) ≤ D i j) ∧
      (∀ i j, 64^2 * (r : ℝ)^8 ≤ D i j ^ 3) ∧
      (∀ i j, D i j ^ 3 ≤ M) := by
  let B := max (16 * (r : ℝ)) (64^2 * (r : ℝ)^8)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hb : 1 ≤ B :=
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 16) hr').trans (le_max_left _ _)
  let D (i j : Fin r) : ℝ := B ^ (12 ^ rank i j : ℕ)
  have hd (i j : Fin r) : B ≤ D i j :=
    le_self_pow₀ hb (pow_ne_zero _ (by decide : (12 : ℕ) ≠ 0))
  have hc (i j : Fin r) : B ≤ D i j ^ 3 :=
    (hd i j).trans (le_self_pow₀ (hb.trans (hd i j)) (by decide))
  have ho : Ordered D := by
    intro i j k l _ _ h
    unfold D
    rw [← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ hb (Nat.pow_le_pow_right (by decide) (rank_lt h))
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin r × Fin r => D b.1 b.2 ^ 3) Finset.univ_nonempty
  let M := D b.1 b.2 ^ 3
  have hM : 1 ≤ M := hb.trans (hc _ _)
  obtain ⟨n, hn⟩ := exists_nat_ge (max M (4 * (r : ℝ)^4 * M^6))
  have hMn := (le_max_left _ _).trans hn
  have hn' : 1 ≤ (n : ℝ) := hM.trans hMn
  exact ⟨n, M, D, by exact_mod_cast hn', hM, hMn,
    ((le_max_right _ _).trans hn).trans (le_self_pow₀ hn' (by decide)), ho,
    fun i j => (le_max_left _ _).trans (hd i j), fun i j => (le_max_right _ _).trans (hc i j),
    fun i j => hmax (i, j) (Finset.mem_univ _)⟩

end Erdos1111.LiuMeng
