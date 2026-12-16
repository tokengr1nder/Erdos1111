module

public import Submission.LiuMengClique
public import Submission.LiuMengCut
public import Submission.LiuMengHigh
public import Submission.LiuMengLink
public import Submission.LiuMengParameters
public import Submission.LiuMengSparse
public import Submission.UniverseTransfer

@[expose] public section

/-!
# Formalizing the Liu–Meng disproof of Erdős Problem 1111

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

Liu and Meng constructed triangle-free graphs of arbitrarily large girth.
We formalize the weaker case with clique number below 4 and `c = 7`.
We adapt Theorem 1 and Lemmas 2–3. Counting four-cliques directly lets
us keep all the vertices and dispense with the high-girth deletion step.
-/

namespace Erdos1111

universe u

namespace LiuMeng

/-- All three requirements hold simultaneously for at least one outcome. -/
theorem exists_good (r : ℕ) (hr : 0 < r) :
    ∃ (n : ℕ) (D : Fin r → Fin r → ℝ) (s : Finset (Ed r n)),
      0 < n ∧ (∀ i j, (r : ℝ) ≤ D i j) ∧ Ordered D ∧
      Linked D s ∧ Sparse D s ∧ (graph s).CliqueFree 4 := by
  classical
  obtain ⟨n, M, D, hn, hM, hMn, hlarge, hO, hD, hbig, hmax⟩ := parameters r hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDR (i j : Fin r) : (r : ℝ) ≤ D i j := by linarith only [hr', hD i j]
  have hD1 (i j : Fin r) : 1 ≤ D i j := hr'.trans (hDR i j)
  let p (e : Ed r n) := D e.1.1 e.2.1 ^ 3 / n
  have hub (e : Ed r n) : p e ≤ M / n := div_le_div_of_nonneg_right (hmax _ _) hn'.le
  have hp (e : Ed r n) : p e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (pow_nonneg (zero_le_one.trans (hD1 _ _)) _) hn'.le,
      (hub e).trans ((div_le_one hn').mpr hMn)⟩
  have hL := link_bound D p hr hn hD hp (fun _ => rfl)
  have hS := sparse_bound D p hr hn hD1 hbig hp (fun _ => rfl)
  have hK := clique_bound p M hn hM hp hub hlarge
  by_contra h
  have htotal : (∑ s : Finset (Ed r n), wt p s) ≤
      ∑ s : Finset (Ed r n), ((if ¬Linked D s then wt p s else 0) +
        (if ¬Sparse D s then wt p s else 0) +
        (if ¬(graph s).CliqueFree 4 then wt p s else 0)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hw := wt_nonneg hp s
    have hbad : ¬(Linked D s ∧ Sparse D s ∧ (graph s).CliqueFree 4) :=
      fun hs => h ⟨n, D, s, hn, hDR, hO, hs⟩
    split_ifs <;> first | linarith only [hw] | exact (hbad (by tauto)).elim
  rw [sum_wt, Finset.sum_add_distrib, Finset.sum_add_distrib] at htotal
  linarith only [htotal, hL, hS, hK]

/-- For every positive threshold there is a finite four-clique-free graph
reaching it in which no two anticomplete sets both require seven colors. -/
theorem counterexample (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (s : Finset (Ed d n)), 0 < n ∧
      (d : ℕ∞) ≤ (graph s).chromaticNumber ∧ (graph s).CliqueFree 4 ∧
      ¬HasPair (graph s) 7 := by
  obtain ⟨n, D, s, hn, hD, hO, hL, hS, hK⟩ := exists_good d hd
  exact ⟨n, s, hn, high hn hD hL, hK, noPair_of_good hO hL hS⟩

end LiuMeng

/-- No positive threshold works at the fixed parameters (4, 7). -/
theorem not_works_four_seven (d : ℕ) (hd : 1 ≤ d) : ¬Works.{u} 4 7 d := by
  obtain ⟨n, s, hn, hchrom, hclique, hpair⟩ := LiuMeng.counterexample d hd
  let : Nonempty (LiuMeng.Vtx d n) := ⟨⟨⟨0, hd⟩, ⟨0, hn⟩⟩⟩
  exact not_works_of_counterexample_zero (LiuMeng.graph s) hchrom
    ((cliqueNum_lt_iff_cliqueFree _ _).mpr hclique) hpair

/-- The case `(t, c) = (4, 7)` refutes the full assertion in Erdős Problem 1111.

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture,
arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735. -/
theorem not_conjecture : ¬Conjecture.{u} := by
  intro h
  obtain ⟨d, hd, hw⟩ := h 4 7 (by decide) (by decide)
  exact not_works_four_seven d hd hw

end Erdos1111
