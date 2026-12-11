# Fractional matching and completion

This is the matching argument for the Allen–Böttcher–Skokan–Sudakov triangle-free packing question [Section 7](https://arxiv.org/abs/2607.17808v2). The completion lemma itself does not assume triangle-freeness. All asymptotics below are as the guest degree parameter $d$ tends to infinity.

## 1. A fractional matching criterion

For a nonnegative square matrix $W=(w_{xi})$ of order $m$, write

```math
C_{ik}=\frac1m\sum_x w_{xi}w_{xk},\qquad
e_i=\frac1m\sum_k (C_{ik}-1)_+ .
```

Here $a_+=\max(a,0)$. Suppose every row and column has mean at least $0.9$ and every $e_i$ is at most $0.01$. There is a doubly stochastic matrix $M$ with

```math
M_{xi}\le 16 w_{xi}/m .
```

Indeed, for row and column sets $A,J$ of relative sizes $s,t$, Cauchy–Schwarz gives

```math
\frac1{m^2}\sum_{x\in A,i\in J}w_{xi}
\le \sqrt{s\left(t^2+0.01t\right)} .
```

To verify this, square the sum over $x\in A$, use the second moment of the row totals over all rows, and sum $C_{ik}$ over $J\times J$.

Suppose $s+t>1$. If $t\le 1/2$, subtract the mass on $A^c\times J$ from the full column mass on $J$. The normalized mass on $A\times J$ is at least $t(0.9-\sqrt{0.51})$. If $t>1/2$, subtract the mass on $A\times J^c$ from the full row mass on $A$, using $1-t<s$. This gives at least $s(0.9-\sqrt{0.51})$. In either case, the sum of capacities $16w_{xi}/m$ on $A\times J$ is at least $m(s+t-1)$. These are exactly the cut inequalities for unit supply and demand at every row and column. Max-flow min-cut proves the claim. By the Birkhoff–von Neumann theorem, one may sample a perfect matching with marginals $M$.

## 2. Completion lemma

Use the following parameters throughout this lemma.

```math
B=d^{20},\qquad K=d^{1/10000},\qquad
b=\lfloor d^{1/200}\rfloor,\qquad q=10^{-12}\log(d)/d .
```

Consider any finite family of disjoint groups. Group $A$ has a set of rows $X_A$ and a set of labels $I_A$ with the same cardinality $m_A$ in $[\tfrac12 d^{-0.01} B,2B]$. The guest graph on the rows has maximum degree at most $2d^{0.99}$, no edge within a group and a matching between any two groups. Two groups are neighbors if some guest edge joins them. A symmetric forbidden relation $F$ on labels has the following property for neighboring groups. Each label in either group has at most a $4q$ fraction of the labels in the other group as forbidden partners.

In each group, we are given a square matrix $W$ with entries in $[0,K]$, all row and column means at least $0.98$, and $e_i\le 0.001$ for every column. Then there is a bijection in each group from rows to labels using positive entries such that no guest edge maps to a forbidden pair.

We prove this by two subdivisions and an application of the local lemma. We use uniform estimates independent of the number of groups. Each group has at most $2Bd$ neighbors. We group all failures at a group or a pair of neighboring groups into one event there and give the bounds below. The symmetric Lovász local lemma then applies.

### The row subdivision

In each group, choose a list of block sizes between $b$ and $2b$ summing to $m_A$ by distributing the remainder. Permute the rows uniformly and independently in the different groups, cutting at the prescribed sizes.

For every row block $S$ and all columns $i,k$ of its parent group, require that the mean of $w_{xi}$ over $x\in S$ differs from its full mean by at most $0.01$, and the mean of $w_{xi}w_{xk}$ differs from $C_{ik}$ by at most $0.001$. The range of either variable has length at most $K^2$. By Hoeffding's inequality for sampling without replacement, the total failure probability within any one group is at most a polynomial in $d$ times $\exp(-\Omega(b/K^4))$.

Also require that at most 100 guest edges run between any two blocks. For a fixed pair of neighboring groups, condition on the subdivision of the first group. Each block there has at most $2b$ distinct neighbors in the second group, with at most one edge per neighbor. The chance that a specified block in the second contains at least 100 of those neighbors is at most

```math
\binom{2b}{100}\left(\frac{2b}{m_A}\right)^{100}
```

where $A$ is the second group. Even summed over all pairs of blocks in the two groups this is $o(d^{-100})$. Grouping the failures by group or neighboring pair gives dependency degree $O(Bd)$, so fix a subdivision with all these properties.

### The label subdivision

Independently for each group, uniformly permute the labels into blocks of the same sizes as its row blocks. Write $J_S$ for the labels assigned to $S$. We require the following conditions.

1. For each $S$ and $x\in S$, the mean of $w_{xi}$ over $i\in J_S$ is at least $0.95$. For each $i$ in the parent group, the mean of $(C_{ik}-1)_+$ over $k\in J_S$ is at most $0.003$. Here $C$ is still computed in the full group. Again the total failure probability at a group is at most a polynomial times $\exp(-\Omega(b/K^4))$. By the row subdivision, this ensures that the restricted matrix on $S\times J_S$ satisfies Section 1. In particular the new excess is at most $0.003+0.001$.
2. For each $S$ let $a_{ST}$ count the guest edges between $S$ and $T$. Write $F(I,J)$ for the number of forbidden pairs with first label in $I$ and second in $J$. Require

```math
Z_S=\sum_T a_{ST} F(J_S,J_T)\le \frac{b^2}{10^5 K^2}.
```

To prove the second probability estimate, fix the labels $J_S$ by conditioning on the choices in its parent group. For every other group involved, a label $j$ has score $`f(j)=F(J_S,\{j\})`$ in $[0,2b]$. Its population mean is at most $8bq$ by the forbidden-degree hypothesis.

Split the coefficients $a_{ST}$ into the 100 layers $1_{a_{ST}\ge l}$ for $1\le l\le100$. In a fixed layer, the selected positions in each other group form a uniform sample without replacement, and the samples from different groups are independent. The number of positions is at most $2b\sum_T a_{ST}\le 8b^2d^{0.99}$. Consequently the expectation of the layer sum is at most $64 b^3 d^{0.99}q$, which is $o(b^2/K^2)$. For clarity, divide the scores by $2b$. The moment generating function at 1 of the sum of these scaled scores is at most $\exp((\mathrm e-1)\mu)$, where $\mu$ is their total mean. This follows by the convex comparison for sampling without replacement, independence across groups and $\exp(u)\le 1+(\mathrm e-1)u$ on $[0,1]$. Markov's inequality at the threshold $b^2/(10^7K^2)$ in unscaled units gives failure probability $\exp(-\Omega(b/K^2))$. Sum over the layers.

All requirements for one group depend only on its own permutation and those of its neighbors, so the dependency degree after grouping by parent group is $O((Bd)^2)$. The local lemma again yields the required choice.

### Assigning the blocks

Independently in each block, sample a perfect matching by Section 1. Each individual marginal is at most $16K/b$. Use one bad event per interacting pair of blocks, meaning that at least one edge between them maps to a forbidden pair. The sum of these event probabilities through any fixed block $S$ is at most

```math
(16K/b)^2 Z_S\le 256/10^5 .
```

An event is independent of the family of events on pairs disjoint from its two blocks. For each event of positive probability $p_E$, use the local lemma parameter $2p_E$. The sum of neighboring parameters is at most $4\cdot 256/10^5<1/2$, so the product of their complements exceeds $1/2$. The asymmetric local lemma gives positive probability of avoiding every forbidden pair. The perfect matchings already use only positive entries. This proves the lemma.
