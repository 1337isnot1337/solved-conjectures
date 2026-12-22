# Lean formalization of the random induced subgraph construction

Two modules cover the [written proof](proof.md).

- `AFKKRandomInducedSubgraphs` proves the main theorem (Sections 1–3) and disproves [Conjecture 2.9 of Alon, Friedgut, Kalai and Kindler](https://arxiv.org/pdf/2208.06858v2#page=7). [Lean source](../../lean/Conjectures/AFKKRandomInducedSubgraphs.lean)
- `AFKKSamplingConsequences` disproves Conjectures 2.8 and 5.1 of the same paper (Section 4) and proves the regular version (Section 5). [Lean source](../../lean/Conjectures/AFKKSamplingConsequences.lean)

No part of the argument is assumed. The recursive graphs, the deterministic upper bound, the averaged lower bound over random marks, the choice of a fixed marking, the iteration with the stated constants, the correlation inequality for the mixed law and the switching construction are all proved in Lean. The proofs use no `sorry` and no custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

**Lean excerpt**

```lean
theorem main_theorem (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ n : ℕ → ℕ, ∃ G : (j : ℕ) → SimpleGraph (Fin (n j)),
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∀ j, p / 4096 * (n j : ℝ) ≤ ((G j).indepNum : ℝ) ∧
        1 - (1 / 2 : ℝ) ^ ((j + 8) ^ 3) ≤
          retainProb p (fun W : Finset (Fin (n j)) =>
            ((G j).induce (W : Set (Fin (n j)))).indepNum = (G j).indepNum)
```

For every fixed $`0 \lt p \le 1`$ there are finite simple graphs $`G_j`$ on $`n_j\to\infty`$ vertices with $`\alpha(G_j)\ge (p/4096)n_j`$ and $`\Pr[\alpha(G_j[W_p])=\alpha(G_j)]\ge 1-2^{-(j+8)^3}`$. Here `indepNum` and `induce` are Mathlib's independence number and induced subgraph. The probability is the explicit finite sum

```math
\mathrm{retainProb}_p(E)=\sum_{W\subseteq V,\ E(W)} p^{|W|}(1-p)^{|V|-|W|}.
```

## Conjecture 2.9

**Lean excerpt**

```lean
def AFKKConjecture29 : Prop :=
  ∃ ε : ℝ → ℝ, (∀ a : ℝ, 0 < a → a < 1 / 2 → 0 < ε a ∧ ε a < 1 / 2) ∧
    MonotoneOn ε (Set.Ioo 0 (1 / 2)) ∧
    ∀ a : ℝ, 0 < a → a < 1 / 2 → ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)),
      (G.indepNum : ℝ) = a * n → expectedIndep G (1 / 2) / n ≤ a - ε a

theorem not_AFKKConjecture29 : ¬ AFKKConjecture29
```

The definition follows the source statement. It asks for a monotone function $`\varepsilon`$ from $`(0,1/2)`$ to $`(0,1/2)`$ such that every graph on $`n\ge1`$ vertices with independence number $`an`$ satisfies $`\mathbb E_W[\alpha(G[W])]/n\le a-\varepsilon(a)`$, where $`W`$ is a binomial random subset. The source calls this function $`\varepsilon^{\ast\ast}`$. `expectedIndep G (1/2)` is the explicit sum of $`2^{-n}\alpha(G[W])`$ over all $`W`$. The disproof uses only positivity of $`\varepsilon`$ at $`a=1/8192`$.

The disproof goes through `padded_graphs`. For each $`j`$ it gives a graph with independence ratio exactly $`1/8192`$, independence number at least $`2^j`$ and unnormalized expected loss

```math
\alpha(H)-\mathbb E\,\alpha(H[W_{1/2}])\le 2^{-j}.
```

As in Section 4 of the proof, the graph is $`G_j`$ for $`p=1/2`$ with a clique joined to every old vertex.

## What the definitions of the construction model

- `stepGraph F q m K s σ` is the single-step graph. It has $`q^3`$ disjoint copies of $`F`$ indexed by `Poly q`, the triples $`(a,b,c)`$ that give $`a+bx+cx^2`$. Group $`0`$ is $`A`$ with labels $`(a,b)\in D^2`$, and group $`x\ge1`$ is $`B_x`$ with labels $`(d,c)`$, $`0\le d\le (x+1)(q-1)`$. Each group has $`K`$ slot cliques with $`s`$ vertices per label. Rules 1–4 are encoded in `grpRel` and `crossRel`. The marking `σ` assigns a mark in $`\{1,\dots,m\}`$ (stored as `σ + 1`) to each copy vertex.
- `step_upper` proves $`\alpha(G)\le (L+m)K`$ for every marking. `step_lower` proves the deterministic lower bound outside the two failure events. `step_exists` proves inequality (1): some fixed marking has failure probability at most $`L^4\eta^2+\lvert\text{labels}\rvert K(1-p_1)^s`$. The probability averages over independent uniform marks and retention bits, as in the proof.
- The probability facts are proved for explicit finite product weights. They are independence of distinct copies, marginals, monotonicity in the retention probability for down-closed events (by a three-state coupling) and the probabilistic method. The fact that distinct quadratics agree at most twice is `roots_card_le`.
- `inv_all` is the induction of Section 3 with $`q_j=2^{j+16}`$, $`m_j=4j(j+1)`$, $`s_j=\lceil 4h_j/p\rceil`$, $`h_j=(j+8)^3`$, $`p_j=p(1-1/(2(j+1)))`$ and $`G_0`$ a clique of size $`s_0`$. It carries $`\alpha(G_j)=K_j`$, failure probability at most $`2^{-h_j}`$ at retention $`p_j`$, $`2^j\le K_j\le 2^{2j^2+51j}`$ and $`pn_j\le R_jK_j`$. The series bound $`R_j\le 4096`$ uses the telescoping identity `series_identity` with value $`12471466`$.

## Conjecture 2.8

**Lean excerpt**

```lean
def alphaStar (𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {x | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (P : Fin r → Finset (Fin n)),
    𝒟 r D ∧ (∀ v, ∃! i, v ∈ P i) ∧ x = lawValue G D P}

def epsStar (𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop) (a : ℝ) : ℝ :=
  sInf {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    0 < n ∧ a ≤ barAlpha G ∧ x = barAlpha G - alphaStar 𝒟 G}

def AFKKConjecture28 (𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 / 2 → 0 < epsStar 𝒟 a

theorem not_AFKKConjecture28 : ¬ AFKKConjecture28 IsPositivelyAssociated

theorem not_AFKKConjecture28_strict : ¬ AFKKConjecture28 IsStrictlyPositivelyAssociated

theorem not_AFKKConjecture28_binomial : ¬ AFKKConjecture28 IsBinomial
```

The source states $`\varepsilon^\ast(\alpha)\gt 0`$ for all $`\alpha\in(0,1/2)`$. Here `barAlpha G` is $`\bar\alpha(G)=\alpha(G)/n`$, and `lawValue G D P` is $`\mathbb E_{R\sim D}[\max_I\mu(I\cap\bigcup_{i\in R}V_i)]`$ for the partition $`P=(V_1,\dots,V_r)`$, whose parts may be empty. The inner maximum is written as the independence number of the induced graph divided by $`n`$. `induce_indepNum_eq_sup` proves that this number is the maximum of $`\lvert I\cap U\rvert`$ over independent sets $`I`$.

The source describes the admissible laws in words, as laws where every $`i`$ belongs to $`R`$ "independently with probability 1/2, and all these events are positively correlated". The class $`\mathcal D`$ of laws is therefore a parameter, and the conjecture is disproved for three classes. In each of them every $`i`$ belongs to $`R`$ with probability $`1/2`$.

- `IsPositivelyAssociated` asks that any two increasing events have nonnegative covariance.
- `IsStrictlyPositivelyAssociated` asks that any two nontrivial increasing events have strictly positive covariance. The empty and the full event are excluded because their covariance with every event is zero.
- `IsBinomial` allows only the uniform law on all subsets.

A smaller class makes the conjecture weaker. `not_AFKKConjecture28_of_class` covers every class of laws with marginals $`1/2`$ that contains, for each $`r\ge1`$, the uniform law or one of the mixtures below with $`0\lt t\le 1/r^2`$. This includes the class of all laws with marginals $`1/2`$ under which the events $`i\in R`$ are pairwise nonnegatively correlated, and the class of those under which they are pairwise strictly positively correlated. For each such class `epsStar_eq_zero` gives the stronger conclusion $`\varepsilon^\ast(a)=0`$ for all $`a\le1/8192`$, and `gap_arbitrarily_small` uses graphs of independence ratio exactly $`1/8192`$.

For the strict class, `mixLaw r t` is the uniform law with probability $`1-t`$ and a common fair coin selecting everything or nothing with probability $`t`$. `mixLaw_covariance` proves that the covariance of two nontrivial increasing events is at least $`t^2/4`$. It uses Harris's inequality in Mathlib's form `IsUpperSet.le_card_inter_finset`. The proof uses $`t=1/N^2`$ on the partition into single vertices. `IsStrictlyPositivelyAssociated.pair` records that any two of the events $`i\in R`$ then occur together with probability more than $`1/4`$.

## Conjecture 5.1

**Lean excerpt**

```lean
def AFKKConjecture51 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℕ, 0 < B ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < τ * (1 / 4) ^ B ∧
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
      (G.indepNum : ℝ) = a * n →
        ∃ 𝒬 : Finpartition (nearMaxFamily G a e), (𝒬.parts.card : ℝ) ≤ (2 : ℝ) ^ (δ * n) ∧
          ∀ 𝒞 ∈ 𝒬.parts, ∃ ℬ : Finset (Finset (Fin n)),
            τ * n ≤ (ℬ.card : ℝ) ∧ IsBlockerFamily 𝒞 B ℬ

theorem not_AFKKConjecture51 : ¬ AFKKConjecture51

theorem not_AFKKConjecture51Weak : ¬ AFKKConjecture51Weak
```

`nearMaxFamily G a e` is the family of inclusion-maximal independent sets of size at least $`(a-e)n`$. `IsBlockerFamily 𝒞 B ℬ` says that $`\mathcal B`$ consists of pairwise disjoint sets of size $`B`$ that each intersect every member of $`\mathcal C`$. Since $`\tau n`$ need not be an integer, a family of $`\tau n`$ sets is read as at least $`\tau n`$ sets. `AFKKConjecture51Weak` asks only for a cover by at most $`2^{\delta n}`$ parts and for $`\lfloor\tau n\rfloor`$ blockers per part. `AFKKConjecture51.weak` proves that the first form implies the second, so both are false. The failure is at $`a=1/8192`$, with the union bound of Section 4 in `success_le_of_blockers`.

## The regular version

**Lean excerpt**

```lean
theorem regular_version :
    ∃ (n : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (n j))),
      (∀ j, ∃ d, n j = 2 * d ∧ (G j).IsRegularOfDegree d) ∧
      (∀ j, 0 < n j ∧ ((G j).indepNum : ℝ) / n j = 1 / 16384) ∧
      Filter.Tendsto (fun j => (G j).indepNum) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun j => retainProb (1 / 2) (fun W : Finset (Fin (n j)) =>
        ∃ I ⊆ W, (G j).IsIndepSet (I : Set (Fin (n j))) ∧ I.card = (G j).indepNum))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun j => ((G j).indepNum : ℝ) - expectedIndep (G j) (1 / 2))
        Filter.atTop (nhds 0)
```

There are regular graphs of degree half their order, with independence ratio exactly $`1/16384`$ and independence number tending to infinity. The probability that a uniformly random vertex subset contains an independent set of maximum size tends to one. The expected unnormalized loss tends to zero. `regular_graphs` gives the bounds for each $`j`$: independence number at least $`2^j`$, probability at least $`1-3\cdot2^{-(j+8)^3}`$ and expected loss at most $`9\cdot2^{-j}`$.

`switching D` is the two-layer graph of Section 5 for an arbitrary finite graph $`D`$, and `threeCopies H` is the disjoint union of three copies of $`H`$. `card_neighbors_switching` proves that every vertex of `switching D` has as many neighbors as $`D`$ has vertices. `upper_switching` and `succ_switching` prove the two bounds on independent sets from Section 5. The switching lemma of [Bai, Chang and Yan](https://arxiv.org/pdf/2608.18963v1#page=5) is not assumed. What the argument needs from it is proved here.

## Scope

The two modules cover the theorem of the written proof, the disproofs of Conjectures 2.8, 2.9 and 5.1, and the regular version. They omit the remark that $`\log n_j=O_p(j^2)`$, apart from the bound $`K_j\le 2^{2j^2+51j}`$ used for the vanishing unnormalized loss. As in the written proof, nothing is claimed about Hamming powers of Kneser graphs or Levine's game.

The shapes of `IsFairLaw`, `IsPositivelyAssociated`, `alphaStar`, `epsStar` and `AFKKConjecture51` follow the public [formalization of the source paper](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2208.06858) (commit `d343daaa`, Apache-2.0). They are restated on the definitions of the first module, and no proof is copied. That project states Conjectures 2.8 and 5.1 and proves that each implies Conjecture 2.9.
