# Lean formalization of the lower bound for the homomorphism threshold of $`K_{1,2,3}`$

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3693) with Claude Opus 5.6.

The module [K123HomThreshold.lean](../../lean/Conjectures/K123HomThreshold.lean) proves every numbered statement of the [written proof](PROOF.md): Theorem 1, Propositions 2 and 6 and Lemmas 3, 4 and 5. It also proves that the conjecture of Gishboliner, Huang and Liu is false. No published theorem is assumed. All names below are in the namespace `K123HomThreshold`.

## Definitions

- `K1 s t` is the complete tripartite graph $`K_{1,s,t}`$, written with Mathlib's `completeMultipartiteGraph`. "Free" is Mathlib's `SimpleGraph.Free`: there is no injective homomorphism from $`H`$.
- `homSet H` is the set of all real $`\alpha\ge0`$ for which there is a finite $`H`$-free graph $`F`$ such that every finite $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ has a homomorphism to $`F`$. `homThreshold H` is its infimum. `homSet_nonempty` proves that the set is not empty when $`H`$ has a vertex, so the infimum is a real threshold and not a default value.
- `graphVCDim G` is Mathlib's `Finset.vcDim` of the family of neighbourhoods of $`G`$.
- `vcHomSet H` and `vcHomThreshold H` are the same with bounded VC-dimension. Here $`\alpha`$ has to work for every $`D`$, and $`F`$ may depend on $`D`$.
- `Covering Q W s t L` collects the hypotheses of Proposition 2 on a finite graph $`Q`$ and a finite indexed family of vertex sets, so repetitions are allowed.
- `GishbolinerHuangLiuConjecture` is Conjecture 1.2 of the source paper, for all $`1\le s\le t`$.

## Main theorems

**Lean excerpt**

```lean
theorem theorem_one : (15 : ℝ) / 44 ≤ homThreshold (K1 2 3) ∧ (1 : ℝ) / 3 < 15 / 44

theorem conjecture_false : ¬ GishbolinerHuangLiuConjecture

theorem proposition_two (h : Covering Q W s t L) (hs : 1 ≤ s) (hst : s ≤ t) :
    (L : ℝ) / (L + Fintype.card ι) ≤ homThreshold (K1 s t)

theorem proposition_six (h : Covering Q W s t L) (hs : 1 ≤ s) (hst : s ≤ t) :
    (L : ℝ) / (L + Fintype.card ι) ≤ vcHomThreshold (K1 s t)

theorem proposition_six_K123 : (15 : ℝ) / 44 ≤ vcHomThreshold (K1 2 3)
```

Here `Fintype.card ι` is the number $`M`$ of sets. The text assumes $`s\ge2`$ and $`L\ge1`$ in Proposition 2. The Lean proof needs only $`s\ge1`$ and no condition on $`L`$.

| Text | Lean |
| --- | --- |
| Proposition 2 | `proposition_two` |
| The case $`Q=K_{t+1}`$ after Proposition 2, giving $`\frac s{1+s+t}`$ | `covering_complete`, `known_lower_bound` (for all $`1\le s\le t`$) |
| Size of $`Q`$: 21 vertices and 35 edges | `Q21_card`, `Q21_edges` |
| Lemma 3 | `lemma_three` |
| Lemma 4 | `lemma_four` |
| Lemma 5 | `lemma_five` |
| Theorem 1 | `theorem_one` |
| Inequality between the two thresholds in Section 3 | `vcHomThreshold_le` |
| Proposition 6 | `proposition_six`, `proposition_six_K123` |

`one_third_lt` and `one_third_lt_vc` state that both thresholds of $`K_{1,2,3}`$ are larger than $`\frac13`$. `homSet_mono`, `mem_homSet_of_lt` and `notMem_homSet_of_lt` show that every $`\alpha`$ above the threshold has the property in the definition and no $`\alpha`$ below it does.

## The proof in Lean

`host` is the graph $`G`$ of Section 1. The lemmas `host_free`, `host_minDegree`, `host_image` and `host_vcDim` are its four properties, and `exists_bad_graph` combines them. The proof follows the text, with these differences.

- The number of copies of $`Q`$ is $`sm\,|F|^m+1`$. The text uses $`sm\,C^m`$.
- `host_vcDim` gives the explicit bound $`2m+2M+s+3`$ for the VC-dimension.
- Proposition 6 is proved first. Proposition 2 follows because the VC-bounded threshold is at most the homomorphism threshold.
- `colorable_of_degree_lt` proves the greedy bound: a finite graph with all degrees less than $`t`$ is $`t`$-colourable.
- Lemma 4 uses that every edge of $`Q`$ lies in at most one triangle. The text looks at the vertices of degree at least 5 instead.

Kernel evaluation (`decide`) checks the finite facts about the graph with 21 vertices: its edge count, the triangles, the eight automorphisms, the degrees in the seven sets and the covering number 120. Lemma 3 is proved by the argument in the text.

## Not covered

Section 4 of the text is a list of open questions. The remark there that the threshold is at most $`\frac12`$ by the Erdős–Stone theorem is not formalized, and neither is the theorem of the source paper on the range in which the conjecture holds. The main results do not use them.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
