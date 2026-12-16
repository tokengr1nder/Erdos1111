module

public import Submission.LiuMengHigh
public import Submission.LiuMengWeights
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A clique estimate for the ordered block construction

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

We adapt §3 of the paper.
For the disproof it suffices to exclude four-cliques. A fixed ordered
quadruple requires six distinct chosen coordinates. Their total weight
after summing over all quadruples is at most `(r*n)^4 * (M/n)^6`.
-/

namespace Erdos1111.LiuMeng

open scoped Classical

variable {r n : ℕ}

private def positions : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun e => e.1 < e.2

private def oriented (x y : Vtx r n) : Ed r n :=
  if x.1 < y.1 then (x,y) else (y,x)

private def six (f : Fin 4 → Vtx r n) : Finset (Ed r n) :=
  positions.image fun e => oriented (f e.1) (f e.2)

private theorem six_card (f : Fin 4 → Vtx r n) (hf : Function.Injective f) :
    (six f).card = 6 := by
  unfold six
  rw [Finset.card_image_iff.mpr]
  · decide
  · intro e he g hg heq
    have h₁ : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have h₂ : g.1 < g.2 := (Finset.mem_filter.mp hg).2
    change oriented (f e.1) (f e.2) = oriented (f g.1) (f g.2) at heq
    unfold oriented at heq
    split at heq <;> split at heq <;>
      simp only [Prod.mk.injEq, hf.eq_iff] at heq
    · exact Prod.ext heq.1 heq.2
    · exact (lt_asymm h₁ (by rw [heq.1, heq.2]; exact h₂)).elim
    · exact (lt_asymm h₁ (by rw [heq.1, heq.2]; exact h₂)).elim
    · exact Prod.ext heq.2 heq.1

private theorem six_of_clique {s : Finset (Ed r n)} (h : ¬(graph s).CliqueFree 4) :
    ∃ f : Fin 4 → Vtx r n, Function.Injective f ∧ six f ⊆ s := by
  let f := SimpleGraph.topEmbeddingOfNotCliqueFree h
  refine ⟨f, f.injective, ?_⟩
  intro e he
  obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp he
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  have hadj : (graph s).Adj (f ij.1) (f ij.2) :=
    f.map_rel_iff.mpr (show (SimpleGraph.completeGraph (Fin 4)).Adj ij.1 ij.2 from hlt.ne)
  rcases hadj with ⟨hxy, hmem⟩ | ⟨hyx, hmem⟩
  · simpa only [oriented, ite_eq_left hxy] using hmem
  · simpa only [oriented, ite_eq_right (not_lt.mpr hyx.le)] using hmem

private theorem clique_arithmetic (M : ℝ) (hn : 0 < n)
    (hbig : 4 * (r : ℝ)^4 * M^6 ≤ (n : ℝ)^2) :
    ((r : ℝ) * n)^4 * (M / n)^6 ≤ 1 / 4 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ = ((r : ℝ)^4 * M^6) / (n : ℝ)^2 := by field_simp
    _ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      rw [mul_comm _ (4 : ℝ), ← mul_assoc]
      exact hbig

/-- A union bound over the ordered quadruples of vertices. -/
theorem clique_bound (p : Ed r n → ℝ) (M : ℝ) (hn : 0 < n) (hM : 1 ≤ M)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (hmax : ∀ e, p e ≤ M / n)
    (hbig : 4 * (r : ℝ)^4 * M^6 ≤ (n : ℝ)^2) :
    (∑ s : Finset (Ed r n), if ¬(graph s).CliqueFree 4 then wt p s else 0) ≤ 1/4 := by
  let hit (f : Fin 4 → Vtx r n) (s : Finset (Ed r n)) :=
    if Function.Injective f ∧ six f ⊆ s then wt p s else 0
  have hnn (f : Fin 4 → Vtx r n) (s : Finset (Ed r n)) : 0 ≤ hit f s := by
    unfold hit
    split
    · exact wt_nonneg hp s
    · exact le_rfl
  have hfixed (f : Fin 4 → Vtx r n) :
      (∑ s : Finset (Ed r n), hit f s) ≤ (M / n)^6 := by
    by_cases hf : Function.Injective f
    · calc
        _ = ∏ e ∈ six f, p e := by simpa only [hit, hf, true_and] using sum_wt_hit hp (six f)
        _ ≤ ∏ _e ∈ six f, M / n := Finset.prod_le_prod₀
          (fun e _ => (hp e).1) (fun e _ => hmax e)
        _ = _ := by rw [Finset.prod_const, six_card f hf]
    · simp only [hit, hf, false_and, ite_false, Finset.sum_const_zero]
      exact pow_nonneg (div_nonneg (zero_le_one.trans hM) (Nat.cast_nonneg _)) _
  calc
    _ ≤ ∑ s : Finset (Ed r n), ∑ f : Fin 4 → Vtx r n, hit f s := by
      apply Finset.sum_le_sum
      intro s _
      split
      · obtain ⟨f, hf⟩ := six_of_clique ‹¬(graph s).CliqueFree 4›
        have h := Finset.single_le_sum (f := fun g => hit g s)
          (fun g _ => hnn g s) (Finset.mem_univ f)
        exact le_trans (le_of_eq (show hit f s = wt p s from ite_eq_left hf).symm) h
      · exact Finset.sum_nonneg fun f _ => hnn f s
    _ = ∑ f : Fin 4 → Vtx r n, ∑ s : Finset (Ed r n), hit f s := Finset.sum_comm
    _ ≤ ∑ _f : Fin 4 → Vtx r n, (M / n)^6 := Finset.sum_le_sum fun f _ => hfixed f
    _ = ((r : ℝ) * n)^4 * (M / n)^6 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
      simp [Vtx]
    _ ≤ 1 / 4 := clique_arithmetic M hn hbig

end Erdos1111.LiuMeng
