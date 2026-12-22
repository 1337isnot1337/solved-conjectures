# Removing the anchor in double partitions

## The problem

A double partition divides a finite vertex set into large sets, called blocks here. Each block is partitioned into small sets, called parts. A set is admissible if in each block it uses at most one part. Equivalently it is independent in the disjoint union of the complete multipartite graphs on the blocks. Following [Borg and Holroyd, *Discrete Mathematics* 309 (2009), 4754–4761](https://doi.org/10.1016/j.disc.2008.05.052), a partition is **unanchored** when every block has at least two parts. Its width is then the number of blocks.

Let $q$ be the width. Denote the parts by $P_{ij}$, where $1\le i\le q$ and $1\le j\le b_i$, with $b_i\ge 2$. Order the parts within each block by nonincreasing size. Then the smallest and largest sizes of maximal admissible sets are

```math
 \mu=\sum_i |P_{i b_i}|,\qquad
 \alpha=\sum_i |P_{i1}|.
```

Indeed a maximal admissible set takes a whole part from every block.

[Holroyd and Talbot, Theorem 14](https://arxiv.org/pdf/math/0307073) treat two complete multipartite components. [Borg and Holroyd, Theorems 1.5 and 1.6 and the paragraph between them](https://staff.um.edu.mt/peter.borg/publications/paper1_final.pdf) discuss the difficulty of removing the anchor, prove the anchored theorem and treat unanchored width three when all small sets have equal size. We treat arbitrary widths at least three and arbitrary part sizes. This resolves that unanchored case of the graph question. It is a partial theorem on the unrestricted [Holroyd–Talbot conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/348).

## Theorem 2

Let an unanchored double partition have width $q\ge 3$. Let $J$ be a nonempty set of positive ranks with maximum $r$, where $2r\le\mu$. Give each rank $k\in J$ an arbitrary positive weight $\lambda_k$. Then **every maximum-weight intersecting family of admissible sets of the admitted ranks is a full star**. For $r\ge2$ its center lies in a largest part of its block. For $r=1$ every single point is the center of a maximum star, and it can be chosen in a largest part. In particular the ordinary rank-$`r`$ conclusion is strict even at $2r=\mu$.

The lower bound on width matters to this strict statement. Take two blocks, each partitioned into two triples, and $r=3$. Use all admissible triples having at least two elements in a fixed part. This intersecting family has $1+3\cdot6=19$ members and no common point. All stars have size $1+2\cdot6+2\binom{3}{2}=19$. The two-block theorem cited above gives maximality.

## 1. Compression and the weak inequality

Write $O=\bigcup_i P_{i1}$. Use [Borg and Holroyd, Lemma 3.2](https://staff.um.edu.mt/peter.borg/publications/paper1_final.pdf) to compress an intersecting family toward the first parts. A move replaces the whole portion in a nonfirst part by its image under a fixed injection into the first part of that block, whenever this gives a new set. The cited lemma makes the final family $\mathcal F$ intersect on $O$. Every move preserves each rank count. We will use their Lemma 3.3 to undo these moves in the equality case.

Apply [Theorem 1](independent-traces.md) with $R=r$ to the compressed family. Denote its trace closure, with dummies, by $\mathcal A$ as in that proof, and keep the same weights $\pi$. If $D(x)=\sum_{k\in J}\lambda_k d_k(x)$ is the weight of a full star, then

```math
 \sum_{k\in J}\lambda_k|\mathcal F\cap I_k(G)|
 \le\sum_{x\in O}\pi_x D(x)\le\max_{x\in O}D(x).              \tag{6}
```

This proves the maximum-star bound. For an extremizer the weights $\pi$ sum to one, since the maximum is positive. Every inequality in the grouped count of Theorem 1 is tight at every admitted rank. In particular the all-first-part slice, for which $O$ is wholly available, has equality at rank $r$ in (2) of that proof. This slice consists of the $r$-subsets of $O$ in $\mathcal F$ and has $\binom{\alpha-1}{r-1}$ members. Every $r$-subset of $O$ in $\mathcal A$ must occur in this slice, since the count of the larger collection was bounded by the same number.

If $\alpha>2r$, the positive tight test on $O$ gives a common point of all traces by the second feature of (2). We may therefore assume $\alpha=\mu=2r$. All parts within each individual block now have the same size. Different blocks can have different part sizes.

Ranks one and two can also be set aside. Rank one is immediate. An intersecting family of pairs with no common point consists of the three edges of a triangle. A pair-star here has at least four members, since every vertex can be paired with every vertex in two other blocks. A singleton, if present, already forces a common point. This proves the result for $r\le 2$ with any admitted ranks and weights.

## 2. At the boundary the allocation is on a single first part

Fix one block $i$. Set $S=O\setminus P_{i1}$, $s=|S|$, and $p=|P_{i1}|=2r-s$. Write $C_h=\binom{h-1}{r-1}$ for $h\ge r$, and $C_h=0$ for $h\lt r$. Write $a_t$ for the number of $t$-sets of $\mathcal A$ within $S$.

The outside sets leaving exactly $S$ available are the nonempty subsets of one of the $b_i-1$ other parts in block $i$. Their counts at size $l>0$ are $(b_i-1)\binom{p}{l}$. With

```math
 M=\sum_{t=0}^{\min(r,s)} a_t\binom{p}{r-t},\qquad C=C_{2r},
```

tightness for this group and (3) of the [trace proof](independent-traces.md), with the term $t=r$ removed, give

```math
 (C-C_s)\pi(S)=M-a_r
       \le (C-C_s)\frac{M}{C}
       \le (C-C_s)\pi(S).
```

We have divided by $b_i-1$ and put $a_r=0$ if $s\lt r$. Since $C-C_s>0$, this forces $M=C\pi(S)$. If $\pi(S)>0$, then the test on $S$ and $p$ dummies has positive equality at size $2r$. The third feature of (2) in the trace proof implies $\pi(P_{i1})=0$. Otherwise $\pi(P_{i1})=1$.

This holds for each block. Consequently one first part has mass one. Call its block $i_0$.

## 3. Two other blocks force a common vertex

Take distinct blocks $j,h$ different from $i_0$. Let

```math
 X_0=O\setminus(P_{j1}\cup P_{h1}),\qquad
 X_1=P_{j2},\qquad X_2=P_{h2}.
```

These sets are nonempty, $\pi(X_0)=1$, and $|X_0|+|X_1|+|X_2|=2r$. Consider the sets of size $r$ on their union meeting all three, called crossing sets. Take all such sets whose intersection with $X_0$ belongs to $\mathcal A$. They intersect pairwise in $X_0$.

Their number equals the number of crossing sets through a fixed point of $X_0$. Indeed, in the group with available set $X_0$, both other blocks must use a nonempty portion of a nonfirst part. The upper count by traces in (4) of the trace proof equals the weighted-star count by equality in (6). Each choice of the two nonfirst parts gives the same two counts, by equality of sizes within each block. Divide by $(b_j-1)(b_h-1)$. The trace condition already ensures a nonempty intersection with $X_0$, and the star count uses $\pi(X_0)=1$.

Apply [Borg and Holroyd, Theorem 2.3](https://staff.um.edu.mt/peter.borg/publications/paper1_final.pdf) with three crossing classes. Its hypotheses hold because $3\le r$ and the ground has $2r$ points. Its exceptional case has only two crossing classes. Thus the crossing family is a full crossing star through some $x\in X_0$.

Put $t_0=\max(1,r-|X_1|-|X_2|)$. Every $t_0$-set of $X_0$ through $x$ extends to a crossing $r$-set with that exact trace. Indeed, $2\le r-t_0\le|X_1|+|X_2|$, both classes are nonempty, and $t_0\le |X_0|$. All those traces belong to $\mathcal A$. Any $r$-set of $O$ through $x$ has at least $t_0$ points in $X_0$, since the removed first parts have the sizes of $X_1,X_2$. By upward closure all those $r$-sets lie in $\mathcal A$.

This already gives $C$ sets on $O$, exhausting the pure test in Section 1. A trace missing $x$ could be extended inside $`O\setminus\{x\}`$ to an $r$-set missing $x$, which is impossible. Thus every compressed member contains $x$.

## 4. Undoing the moves

In both the boundary and larger-size cases, a maximizing compressed family lies in a star. Since every weight is positive it must be that full star on the admitted ranks. In particular it contains the full star at rank $r$.

Each compression acts separately at each rank. Going backwards on the top rank, [Borg and Holroyd, Lemma 3.3](https://staff.um.edu.mt/peter.borg/publications/paper1_final.pdf) makes the preceding family a full star whenever the move changed that rank. If it did not, the star is unchanged. The original rank-$`r`$ family is therefore a full star through some $y$.

A smaller member missing $y$ cannot meet every member of this star. Extend $y$ to a maximal admissible set of size at least $2r$ and remove the smaller member's points. There are still at least $r$ points including $y$, giving a disjoint member of the star. So every member contains $y$, and maximality fills out the entire star. This proves Theorem 2.
