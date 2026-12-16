module

public import Submission.LiuMengBasic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A first moment bound for thin sets of vertices

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt Lemma 3 of the paper.
For a thin set of size m, the smaller end of each block pair has size at
most both m and n/D^12. Cubing the proposed bound lets us use the first
bound twice and the second once.
-/

namespace Erdos1111.LiuMeng

private theorem small_end_bound {t r n m D u : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hD : 1 ≤ D)
    (hbig : 64 ^ 2 * r ^ 8 ≤ D ^ 3) (hcube : t ^ 3 * m ^ 2 = (64 * r * n) ^ 2)
    (hu : 0 ≤ u) (hum : u ≤ m) (hus : u * D ^ 12 ≤ n) :
    t * r ^ 2 * D ^ 3 * u ≤ n := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hn.le
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  calc
    (t * r ^ 2 * D ^ 3 * u) ^ 3 * m ^ 2 =
        t ^ 3 * m ^ 2 * (r ^ 6 * D ^ 9 * u ^ 3) := by ring
    _ = (64 ^ 2 * r ^ 8) * (n ^ 2 * D ^ 9 * u ^ 3) := by rw [hcube]; ring
    _ ≤ D ^ 3 * (n ^ 2 * D ^ 9 * u ^ 3) :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = n ^ 2 * (u * D ^ 12) * u ^ 2 := by ring
    _ ≤ n ^ 2 * n * m ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hus (sq_nonneg _))
        (pow_le_pow_left₀ hu hum 2) (sq_nonneg _) (by positivity)
    _ = n ^ 3 * m ^ 2 := by ring

private theorem pair_bound {t r n m D u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hD : 1 ≤ D)
    (hbig : 64 ^ 2 * r ^ 8 ≤ D ^ 3) (hcube : t ^ 3 * m ^ 2 = (64 * r * n) ^ 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hum : u ≤ m) (hvm : v ≤ m)
    (hs : u * D ^ 12 ≤ n ∨ v * D ^ 12 ≤ n) :
    t * r ^ 2 * (u * v * (D ^ 3 / n)) ≤ m := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn]
  rcases hs with h | h
  · have hle := small_end_bound hn hm hD hbig hcube hu hum h
    calc
      _ = (t * r ^ 2 * D ^ 3 * u) * v := by ring
      _ ≤ n * m := mul_le_mul hle hvm hv hn.le
      _ = _ := mul_comm _ _
  · have hle := small_end_bound hn hm hD hbig hcube hv hvm h
    calc
      _ = (t * r ^ 2 * D ^ 3 * v) * u := by ring
      _ ≤ n * m := mul_le_mul hle hum hu hn.le
      _ = _ := mul_comm _ _

/-- The expected number of edges of a thin set is at most its size
divided by the parameter used in the exponential moment estimate. -/
theorem mean_le {r n : ℕ} (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (X : Finset (Vtx r n)) (t : ℝ) (hr : 0 < r) (hn : 0 < n)
    (hD : ∀ i j, 1 ≤ D i j) (hbig : ∀ i j, 64 ^ 2 * (r : ℝ) ^ 8 ≤ D i j ^ 3)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n) (hne : X.Nonempty)
    (hthin : Thin D X) (_ht : 1 ≤ t) (hcube : t ^ 3 * (X.card : ℝ) ^ 2 =
        (64 * (r : ℝ) * n) ^ 2) :
    t * (∑ e ∈ arcs X, p e) ≤ X.card := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hm : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hf (i : Fin r) : ((fiber X i).card : ℝ) ≤ X.card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  let block (e : Ed r n) : Fin r × Fin r := (e.1.1, e.2.1)
  have hpair (b : Fin r × Fin r) :
      t * (r : ℝ) ^ 2 * (∑ e ∈ arcs X with block e = b, p e) ≤ X.card := by
    obtain ⟨i, j⟩ := b
    by_cases hij : i < j
    · have hset : (arcs X).filter (fun e => block e = (i, j)) =
          fiber X i ×ˢ fiber X j := by
        ext ⟨x, y⟩
        simp only [arcs, fiber, block, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, _⟩, hxi, hyj⟩
          exact ⟨⟨hx, hxi⟩, hy, hyj⟩
        · rintro ⟨⟨hx, hxi⟩, hy, hyj⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hxi, hyj]; exact hij⟩, hxi, hyj⟩
      have hconst : (∑ e ∈ arcs X with block e = (i, j), p e) =
          ∑ _e ∈ fiber X i ×ˢ fiber X j, D i j ^ 3 / n := by
        rw [hset]
        apply Finset.sum_congr rfl
        intro e he'
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp he'
        have hxi : e.1.1 = i := (Finset.mem_filter.mp hx).2
        have hyj : e.2.1 = j := (Finset.mem_filter.mp hy).2
        rw [he, hxi, hyj]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      exact pair_bound hn' hm (hD i j) (hbig i j) hcube (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (hf i) (hf j) (hthin i j hij)
    · have hempty : (arcs X).filter (fun e => block e = (i, j)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e he' heq
        have hlt : e.1.1 < e.2.1 := (Finset.mem_filter.mp he').2
        have h : e.1.1 = i ∧ e.2.1 = j := Prod.mk.inj heq
        rw [h.1, h.2] at hlt
        exact hij hlt
      rw [hempty, Finset.sum_empty, mul_zero]
      exact hm.le
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpair b)
  rw [← Finset.mul_sum, Finset.sum_fiberwise, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at htotal
  apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
  calc
    _ = t * (r : ℝ) ^ 2 * (∑ e ∈ arcs X, p e) := by ring
    _ ≤ _ := htotal
    _ = _ := by ring

end Erdos1111.LiuMeng
