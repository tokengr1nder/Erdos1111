module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# Finite product weights for the Liu–Meng construction

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We sum over all subsets of a finite type. The same product identity gives
normalization, the two containment events, and the exponential moment used
to bound the upper tail of an intersection size.
-/

namespace Erdos1111.LiuMeng

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Weight of the outcome in which exactly the elements of `s` are chosen. -/
noncomputable def wt (p : α → ℝ) (s : Finset α) : ℝ :=
  ∏ i, if i ∈ s then p i else 1 - p i

theorem wt_nonneg {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset α) : 0 ≤ wt p s := by
  apply Finset.prod_nonneg
  intro i _
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

private theorem sum_choices (f g : α → ℝ) :
    (∑ s : Finset α, ∏ i, if i ∈ s then f i else g i) = ∏ i, (f i + g i) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · exact Finset.prod_ite_of_true (fun _ hi => hi) f g
  · exact Finset.prod_ite_of_false (fun _ hi => Finset.mem_compl.mp hi) f g

theorem sum_wt (p : α → ℝ) : (∑ s : Finset α, wt p s) = 1 := by
  unfold wt
  rw [sum_choices p (fun i => 1 - p i)]
  simp

/-- Multiply the weight by `x` at each chosen index of `T` and by `y` at
each unchosen one. Indices outside `T` contribute a factor of one. -/
theorem sum_wt_transform (p : α → ℝ) (T : Finset α) (x y : ℝ) :
    (∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then x else y) =
      ∏ i ∈ T, (p i * x + (1 - p i) * y) := by
  let f (i : α) := if i ∈ T then p i * x else p i
  let g (i : α) := if i ∈ T then (1 - p i) * y else 1 - p i
  calc
    _ = ∑ s : Finset α, ∏ i, if i ∈ s then f i else g i := by
      apply Finset.sum_congr rfl
      intro s _
      unfold wt
      rw [← Finset.prod_ite_mem_eq T (fun i => if i ∈ s then x else y),
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hT : i ∈ T <;> by_cases hs : i ∈ s <;> simp [f, g, hT, hs]
    _ = ∏ i, (f i + g i) := sum_choices f g
    _ = _ := by
      rw [← Finset.prod_ite_mem_eq T (fun i => p i * x + (1 - p i) * y)]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hT : i ∈ T <;> simp [f, g, hT]

theorem sum_wt_miss {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) :
    (∑ s : Finset α, if Disjoint T s then wt p s else 0) ≤ Real.exp (-(∑ i ∈ T, p i)) := by
  calc
    _ = ∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then (0 : ℝ) else 1 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : Disjoint T s
      · have hprod : (∏ i ∈ T, if i ∈ s then (0 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun _ hi => ite_eq_right (Finset.disjoint_left.mp h hi)
        rw [ite_eq_left h, hprod, mul_one]
      · obtain ⟨i, hi, his⟩ := Finset.not_disjoint_iff.mp h
        have hprod : (∏ j ∈ T, if j ∈ s then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero hi (ite_eq_left his)
        rw [ite_eq_right h, hprod, mul_zero]
    _ = ∏ i ∈ T, (1 - p i) := by rw [sum_wt_transform]; simp
    _ ≤ ∏ i ∈ T, Real.exp (-p i) :=
      Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hp i).2)
        (fun i _ => Real.one_sub_le_exp_neg (p i))
    _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib]

theorem sum_wt_hit {p : α → ℝ} (_hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) :
    (∑ s : Finset α, if T ⊆ s then wt p s else 0) = ∏ i ∈ T, p i := by
  calc
    _ = ∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : T ⊆ s
      · have hprod : (∏ i ∈ T, if i ∈ s then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun _ hi => ite_eq_left (h hi)
        rw [ite_eq_left h, hprod, mul_one]
      · obtain ⟨i, hi, his⟩ := Finset.not_subset.mp h
        have hprod : (∏ j ∈ T, if j ∈ s then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi (ite_eq_right his)
        rw [ite_eq_right h, hprod, mul_zero]
    _ = _ := by rw [sum_wt_transform]; simp

theorem sum_wt_tail {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) (t : ℝ) (ht : 1 ≤ t) (q : ℕ) :
    (∑ s : Finset α, if q ≤ (T ∩ s).card then wt p s else 0) * t ^ q ≤
      Real.exp (t * (∑ i ∈ T, p i)) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  calc
    _ ≤ ∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then t else 1 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro s _
      rw [Finset.prod_ite_mem T s (fun _ => t), Finset.prod_const]
      split
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht ‹_›) (wt_nonneg hp s)
      · rw [zero_mul]
        exact mul_nonneg (wt_nonneg hp s) (pow_nonneg ht0 _)
    _ = ∏ i ∈ T, (p i * t + (1 - p i) * 1) := sum_wt_transform p T t 1
    _ ≤ ∏ i ∈ T, (1 + t * p i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (mul_nonneg (hp i).1 ht0)
          (mul_nonneg (sub_nonneg.mpr (hp i).2) zero_le_one)
      · intro i _
        rw [mul_one, mul_comm (p i), add_comm (1 : ℝ)]
        exact add_le_add_right (sub_le_self _ (hp i).1) _
    _ ≤ Real.exp (∑ i ∈ T, t * p i) :=
      Real.prod_one_add_le_exp_sum T (fun i => mul_nonneg ht0 (hp i).1)
    _ = _ := by rw [Finset.mul_sum]

end Erdos1111.LiuMeng
