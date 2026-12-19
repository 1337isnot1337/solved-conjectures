# Lean formalization of the random induced subgraph construction

The module `AFKKRandomInducedSubgraphs` formalizes the main theorem of the [written proof](proof.md) and its consequence for [Conjecture 2.9 of Alon, Friedgut, Kalai and Kindler](https://arxiv.org/pdf/2208.06858v2#page=7). It does not assume the construction or the probability estimates. The recursive graphs, the deterministic upper bound, the averaged lower bound over random marks, the choice of a fixed marking and the iteration with the stated constants are all proved in Lean. The accepted proofs use no `sorry` and no custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/AFKKRandomInducedSubgraphs.lean)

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

## What the definitions model

- `stepGraph F q m K s σ` is the single-step graph. It has $`q^3`$ disjoint copies of $`F`$ indexed by `Poly q`, the triples $`(a,b,c)`$ that give $`a+bx+cx^2`$. Group $`0`$ is $`A`$ with labels $`(a,b)\in D^2`$, and group $`x\ge1`$ is $`B_x`$ with labels $`(d,c)`$, $`0\le d\le (x+1)(q-1)`$. Each group has $`K`$ slot cliques with $`s`$ vertices per label. Rules 1–4 are encoded in `grpRel` and `crossRel`. The marking `σ` assigns a mark in $`\{1,\dots,m\}`$ (stored as `σ + 1`) to each copy vertex.
- `step_upper` proves $`\alpha(G)\le (L+m)K`$ for every marking. `step_lower` proves the deterministic lower bound outside the two failure events. `step_exists` proves inequality (1): some fixed marking has failure probability at most $`L^4\eta^2+\lvert\text{labels}\rvert K(1-p_1)^s`$. The probability averages over independent uniform marks and retention bits, as in the proof.
- The probability facts are proved for explicit finite product weights. They are independence of distinct copies, marginals, monotonicity in the retention probability for down-closed events (by a three-state coupling) and the probabilistic method. The fact that distinct quadratics agree at most twice is `roots_card_le`.
- `inv_all` is the induction of Section 3 with $`q_j=2^{j+16}`$, $`m_j=4j(j+1)`$, $`s_j=\lceil 4h_j/p\rceil`$, $`h_j=(j+8)^3`$, $`p_j=p(1-1/(2(j+1)))`$ and $`G_0`$ a clique of size $`s_0`$. It carries $`\alpha(G_j)=K_j`$, failure probability at most $`2^{-h_j}`$ at retention $`p_j`$, $`2^j\le K_j\le 2^{2j^2+51j}`$ and $`pn_j\le R_jK_j`$. The series bound $`R_j\le 4096`$ uses the telescoping identity `series_identity` with value $`12471466`$.

## Scope

The module covers the main theorem in full and the disproof of Conjecture 2.9. It does not formalize the consequences for Conjectures 2.8 and 5.1 or the regular version in Section 5, which cites an external switching lemma. It also omits the remark that $`\log n_j=O_p(j^2)`$, apart from the bound $`K_j\le 2^{2j^2+51j}`$ used for the vanishing unnormalized loss.
