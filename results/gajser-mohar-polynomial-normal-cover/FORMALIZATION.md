# Lean formalization of the polynomial normal-cover bounds

The source is the written result in [PROOF.md](PROOF.md), which answers the question at the end of §4 of Gajser and Mohar, *Minimal Normal Graph Covers*. The Lean module `GajserMoharNormalCover` formalizes both bounds of the main theorem. The asymptotic $N(c,s)=\Theta_c(s^c)$ follows on paper from the two theorems; Lean defines neither $N$ nor the asymptotic statement.

## Definitions

`GajserMoharNormalCover.IsNormalCover G C S` takes a Mathlib `SimpleGraph G` on a vertex type `V` and two families `C S : Finset (Finset V)`. It requires that:

- every member of `C` is a clique of `G` (`SimpleGraph.IsClique`);
- every member of `S` is a stable set of `G` (`SimpleGraph.IsIndepSet`);
- every vertex lies in some member of `C` and in some member of `S`;
- every member of `C` meets every member of `S`.

The clique and stable-set size bounds are separate hypotheses `∀ K ∈ C, K.card ≤ c` and `∀ T ∈ S, T.card ≤ s`. The families may contain empty sets or duplicates, and the empty graph is allowed, exactly as in the written definition.

## Upper bound

`GajserMoharNormalCover.card_le_sum_pow`: for every finite type `V`, every simple graph on `V` and every normal cover whose cliques have at most $c$ vertices and whose stable sets have at most $s$ vertices,

```math
|V|\le s+s^2+\cdots+s^c .
```

This holds for all natural numbers $c$ and $s$. When $c=0$ or $s=0$ the bound forces $V$ to be empty.

**Lean excerpt**

```lean
theorem card_le_sum_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C S : Finset (Finset V)) (h : IsNormalCover G C S) (c s : ℕ)
    (hc : ∀ K ∈ C, K.card ≤ c) (hs : ∀ T ∈ S, T.card ≤ s) :
    Fintype.card V ≤ ∑ i ∈ Finset.Icc 1 c, s ^ i
```

The proof follows the written argument. It fixes one stable set $S_0$ and, for each $v\in S_0$, forms the union $X_v$ of the sets $`C\setminus\{v\}`$ over the cliques $C$ that contain $v$. The restricted families give a normal cover of $X_v$ with clique bound $c-1$. The auxiliary theorem `relative_bound` states this for a vertex subset $U$ and is proved by induction on $c$. The recursion $|U|\le s(1+N(c-1,s))$ is closed by `sum_Icc_succ`.

## Lower bound

`GajserMoharNormalCover.exists_normalCover_card_eq`: if $1\le c$ and $s\ge c+1$, put $b=\lfloor (s-1)/c\rfloor+1$. Then some finite simple graph has a normal cover with cliques of size at most $c$ and stable sets of size at most $s$, and it has exactly $b+b^2+\cdots+b^c$ vertices.

**Lean excerpt**

```lean
theorem exists_normalCover_card_eq (c s : ℕ) (hc : 1 ≤ c) (hs : c + 1 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (C S : Finset (Finset V)),
      IsNormalCover G C S ∧ (∀ K ∈ C, K.card ≤ c) ∧ (∀ T ∈ S, T.card ≤ s) ∧
      Fintype.card V = ∑ i ∈ Finset.Icc 1 c, ((s - 1) / c + 1) ^ i
```

The witness is the prefix-tree construction from the written proof. The vertex type `Node c b` consists of the words of length $1,\dots,c$ over `Fin b`, which are the nonroot nodes of the rooted $b$-ary tree of depth $c$. `treeGraph` joins two distinct nodes when one is a prefix of the other. `pathClique l` is the set of prefixes of a full word `l`. `pathStable l` contains the nodes that follow `l` up to their parent and either have depth $c$ or leave `l` at their last letter. In Lean every full word indexes a stable set; words with the same first $c-1$ letters give the same set. The module proves that each stable set has at most $c(b-1)+1\le s$ elements. It also proves that both families cover every node, that each path clique meets each stable set (at its first disagreement with the defining path, or at the leaf), and that the vertex count is $b+\cdots+b^c$.

## Scope

Both inequalities of the main theorem in PROOF.md are fully formalized for all parameters stated there. The additional permutation bound $`N(c,s)\le (c+s-1)!/((c-1)!\,(s-1)!)`$ from the last section of PROOF.md is **not** formalized. Neither is the weighted inequality behind it. The module does not define the extremal function $N(c,s)$ itself; the two theorems give its upper bound and its lower-bound witness directly.

Both main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The module uses no `sorry`, no `native_decide` and no custom axioms.

[Lean source](../../lean/Conjectures/GajserMoharNormalCover.lean)
