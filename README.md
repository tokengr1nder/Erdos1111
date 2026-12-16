# Lean formalization of a weaker case of Liu and Meng’s disproof of Erdős 1111

Chenghua Liu and Boning Meng, A disproof of the El-Zahar-Erdős conjecture, arXiv:2611.24735 (2026), https://arxiv.org/abs/2611.24735.

**Liu and Meng** disproved the conjecture using triangle-free graphs of
arbitrarily large girth. This repository formalizes a weaker case in Lean,
with **clique number below 4 and $c = 7$**. We claim no new mathematical result.

## What the Lean theorem says

For every positive integer $d$ there is a finite graph $G$ with
$\chi(G)\ge d$ and $\omega(G)<4$ in which any two disjoint vertex sets
whose induced graphs both require at least seven colors have an edge
between them. Hence no threshold $d$ works for the fixed pair $(4,7)$.
This suffices to answer [Erdős problem 1111](https://www.erdosproblems.com/1111)
in the negative.

* [Official.lean](Submission/Official.lean) proves `Erdos1111.erdos_1111`.
  The definition of `Anticomplete` and the proposition inside the negation
  are taken verbatim from the [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/1111.lean#L36-L68).
  The outer negation records the answer. The proof derives the repository's
  internal formulation from a hypothetical positive answer, contradicting
  `Erdos1111.not_conjecture`.
* [Disproof.lean](Submission/Disproof.lean) supplies the counterexamples
  and the proof that every positive threshold fails. The internal
  formulation uses `Fintype` and `cliqueNum`, and separates disjointness
  from the absence of cross edges.
* [Challenge.lean](Challenge.lean) gives Comparator the same statement
  independently of the solution. Its single intentional placeholder is
  confined to the challenge. The proof imports only Mathlib and the
  modules in [Submission](Submission).

## How the formalization uses the paper

The argument follows [Theorem 1 and Lemmas 2–3](https://arxiv.org/html/2611.24735v1).
It uses $d$ independent vertex blocks of equal size. The [link condition](Submission/LiuMengLink.lean)
requires edges between large subsets of different blocks. In a coloring
with fewer than $d$ colors, the most frequent color chosen in each block
would have to be different in every block.

The [sparsity bound](Submission/LiuMengSparse.lean) makes every set that
is small on at least one side of each block pair three-colorable. The
[ordered cut argument](Submission/LiuMengCut.lean) then forces an edge
between any two disjoint sets each requiring seven colors.

To obtain the weaker clique bound, we [count four-cliques](Submission/LiuMengClique.lean)
directly. Each requires six edges. A union bound gives a positive probability
that the graph has the two conditions above and no four-clique. This avoids
the short-cycle deletion step in the paper. The Lean proof does not establish
triangle-freeness or arbitrary girth.

## Verification

The project pins Lean 4.35.0-rc2 and its matching Mathlib. From a clean checkout,

```sh
lake exe cache get
lake --wfail build Submission.Official
lake env leanchecker --fresh --verbose Submission.Official
```

To inspect the axiom dependencies, use the following in a separate Lean file.

```lean
import Submission.Official

#print axioms Erdos1111.not_conjecture
#print axioms Erdos1111.erdos_1111
```

The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
[comparator.json](comparator.json) selects the single negative answer.
The [Palomar preflight](.github/workflows/preflight.yml) is manually dispatched.

## Attribution and license

Tokengrinder maintains the Lean formalization. AI agents assisted substantially
with the Lean development and verification. See [formalization.yaml](formalization.yaml)
for the source relationships and automation details. The problem definition
and proposition are credited to the Formal Conjectures Authors. The code is
licensed under [Apache 2.0](LICENSE).
