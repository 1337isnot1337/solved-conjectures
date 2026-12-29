# Lean formalization of the rigidity of random graphs

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean proofs](https://github.com/1337isnot1337/solved-conjectures/pull/3875) with Claude Opus 5.6.
The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-graph-rigidity/PROOF.md) is by Claude and Cinna Davis.

The Lean development proves Theorem 1 of the [written proof](PROOF.md), which is Conjecture 1.11 of Krivelevich, Lew and Michaeli, without additional assumptions. No published theorem is taken as a hypothesis. The [root module](../../lean/Conjectures/RandomGraphRigidity.lean) imports all files. All names below are in the namespace `RandomGraphRigidity`.

## Main theorems

They are in [Main.lean](../../lean/Conjectures/RandomGraphRigidity/Main.lean).

**Lean excerpt**

```lean
theorem random_graph_isRigid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) / Real.log n) atTop atTop) :
    Tendsto (fun n => G(Fin n, p n)
      {G | ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * (1 - √(1 - p n)) * n → IsRigid d G}) atTop (𝓝 1)
```

- `random_graph_isRigid` is Theorem 1. Let $`0\lt\varepsilon\lt1`$ and let $`\frac{np(n)}{\log n}\to\infty`$. Then the probability that $`G(n,p(n))`$ is $`d`$-rigid for all $`d\le(1-\varepsilon)(1-\sqrt{1-p(n)})n`$ tends to 1. The sequence $`p(n)\in[0,1]`$ is arbitrary, so constant $`p`$ and $`p\to0`$ are both covered.
- `random_graph_globallyRigid` is the same statement for global $`d`$-rigidity.
- `random_graph_not_isRigid` is the sharpness. Let $`\varepsilon\gt0`$ and $`np(n)\to\infty`$. Then the probability that $`G(n,p(n))`$ is not $`d`$-rigid for any $`d`$ with $`(1+\varepsilon)(1-\sqrt{1-p(n)})n\le d\lt n`$ tends to 1.
- `random_graph_isRigid_littleO` is the conjecture with an error term: there are $`\delta(n)\gt0`$ with $`\delta(n)\to0`$ such that the probability that $`G(n,p(n))`$ is $`d`$-rigid for all $`d\le(1-\delta(n))(1-\sqrt{1-p(n)})n`$ tends to 1.
- `random_graph_half` is the case $`p=\frac12`$, where the constant is $`1-\frac1{\sqrt2}`$, with its sharpness.

## What the definitions model

- `G(Fin n, p n)` is the binomial random graph of Mathlib, a probability measure on `SimpleGraph (Fin n)`. The proof uses finite sums over sets of pairs, and `real_eq_Pr` shows that they give the same probabilities.
- `IsRigid d G` and `GloballyRigid d G` come from the [codegree rigidity development](../../lean/Conjectures/CodegreeRigidity/Basic.lean). A configuration is generic if its coordinates are algebraically independent over $`\mathbb Q`$. `IsRigid` says that every generic framework of the graph is infinitesimally rigid. For $`n\ge d+1`$ this holds exactly if the rigidity matrix of some framework has rank $`dn-\binom{d+1}2`$ (`isRigid_iff_exists_rank`), which is the definition in the source paper. `GloballyRigid` says that every configuration with the same edge lengths as a generic one has the same distances between all pairs of vertices.
- `locallyRigid_of_isRigid` shows that the generic frameworks of a graph with `IsRigid` are also rigid in the metric sense: every configuration near them with the same edge lengths has the same distances between all pairs of vertices. The converse is not proved, so `random_graph_not_isRigid` is a statement on infinitesimal rigidity.

## The numbered statements of the proof

| Statement | Lean theorem | File |
|---|---|---|
| Fact 2 | `fact_two` | [Facts](../../lean/Conjectures/RandomGraphRigidity/Facts.lean) |
| Lemma 3 | `rank_min_degree` | [Closure](../../lean/Conjectures/RandomGraphRigidity/Closure.lean) |
| Lemma 4 | `exists_clique` | [Clique](../../lean/Conjectures/RandomGraphRigidity/Clique.lean) |
| Lemma 5 | `lemma_five` | [Process](../../lean/Conjectures/RandomGraphRigidity/Process.lean) |
| Lemma 6 | `sum_blk_le`, `lemma_six` | [Tensor](../../lean/Conjectures/RandomGraphRigidity/Tensor.lean), [Pattern](../../lean/Conjectures/RandomGraphRigidity/Pattern.lean) |
| Proposition 7 | `beta_tendsto` | [Density](../../lean/Conjectures/RandomGraphRigidity/Density.lean) |
| Lemma 8 | `lemma_eight` | [Deficit](../../lean/Conjectures/RandomGraphRigidity/Deficit.lean) |
| Lemma 9 | `lemma_nine` | [Process](../../lean/Conjectures/RandomGraphRigidity/Process.lean) |
| Lemma 10 | `lemma_ten` | [Process](../../lean/Conjectures/RandomGraphRigidity/Process.lean) |

Some statements are slightly different from the text.

- The products in Lemma 6 and Proposition 7 are formed with real vectors, not complex ones.
- Lemma 4 is stated for the closure of any set of pairs and holds for all $`n\ge\frac4c`$.
- Lemma 8 is uniform in the dimension. If $`0\le q\le\kappa^2`$, $`0\lt\kappa\le1`$ and $`\kappa\lt\kappa'`$, then for every $`\delta\gt0`$ and all large $`n`$ the expected defect of the rank of $`G(n,1-q)`$ is at most $`\delta n^2`$ for all $`d\le(1-\kappa')n`$.
- Lemma 9 holds for $`0\lt\varepsilon\le1`$, every $`\alpha\gt0`$, every sequence $`d\to\infty`$ and any number $`\tau\ge(1+\varepsilon)dn`$ of pairs. Lemma 10 holds for $`0\lt\varepsilon\le1`$, $`0\lt\alpha\le1`$, $`\eta\gt0`$, $`d\to\infty`$ with $`\frac dn\to0`$, $`t_0\ge(1+\varepsilon)dn`$ and $`\tau\ge\eta dn`$.

## Differences between the two proofs

- The proof of Theorem 1 in Lean replaces the sequence of uniformly random pairs by independent binomial random sets, so it needs no coupling. It uses binomial forms of Lemmas 5, 9 and 10 (`Pr_missing_le`, `Pr_not_contracted_le`, `Pr_stage_le`) with other constants. The coupling remark of Section 2 is not formalized.
- Proposition 7 is proved without exchangeable arrays. A finite variance argument and independent copies of the closure of a random pattern replace the theorem of Aldous and Hoover. The derivative formula of Step 1 is not formalized.
- Equation (4.1) is proved as the inequality that the proof needs (`duality`).
- The theorem on complements of graphs of bounded degree is proved in the form that Lemma 4 uses (`isRigid_of_compl`). The bad vectors are counted over a large finite field, where the text uses dimensions of varieties.
- The step from $`(d+1)`$-rigid to globally $`d`$-rigid is the theorem `IsRigid.globallyRigid` of the codegree rigidity development.

The earlier bounds, the remarks of Section 6 and the finite check in Python are not part of the formalization.
