# Sharp fractional Helly order and the number of voters in sample compression

Fix $d\ge1$ and write $r=2^d$ and $q=r-1$. We prove two statements.

1. Over set systems of primal VC dimension at most $d$, the sharp universal fractional Helly order is $r$. We give a weighted inequality.
2. For every $s\ge1$, the sharp universal maximum pointwise error obtainable with at most $s$ first representatives and a bounded number of probes is $\min(1,q/s)$. Thus the minimum number for a strict majority is $2^{d+1}-1$.

The probe budget in the second statement can depend on $d,s$ and is independent of the sample size and the class. The upper bound below uses a very large budget. Determining whether the total compression message can always have size $O(d)$ remains open here.

## Intersections of random sets

Let $\mathcal F$ be a finite family of subsets of a finite set $X$ of VC dimension at most $d$. Give its members any probability law. For independent draws $F_1,\ldots,F_r$ with that law, put

```math
p=\Pr\left(\bigcap_{i=1}^{r} F_i\ne\varnothing\right),
\qquad
\delta=\max_{x\in X}\Pr(x\in F_1).
```

Take the maximum to be zero for an empty ground set.

**Intersection inequality.**

```math
p^{\,2^r}\le (d+1)r\delta.
```

The idea is to find simultaneous intersection witnesses for $d+1$ carefully chosen groups of sets. The pattern of groups will ensure that each witness is independent of all sets that need to miss it.

**Proof.** Take $r$ pairs of independent draws, all $2r$ draws mutually independent. A transversal takes one draw from each pair. The probability that **every** transversal has nonempty intersection is at least $p^{2^r}$. Indeed, start with one draw in each position. Double the positions one at a time, requiring every choice among the copies so far to have nonempty intersection. Just before a doubling, condition on all draws except the position being doubled. If the conditional success probability is $a$, after doubling it is $a^2$. Taking expectations and using Jensen gives at least the square of the previous probability at each step.

Index the draws by all binary strings of length $d+1$, putting complementary strings in each pair. For each bit position $b$, the strings having a one in that position index a transversal. When its intersection is nonempty, choose a witness $x_b$ from the intersection by a fixed order on $X$. This choice uses only that transversal. For each string with zero at $b$, its draw is independent of the choice, so the probability that the witness exists and this draw contains it is at most $\delta$. The union over all such incidents has probability at most $(d+1)r\delta$. We have not conditioned on simultaneous success of the transversals in estimating this probability.

If every transversal succeeds and none of these incidents occurs, each draw contains precisely the witnesses corresponding to its one bits. The witnesses are distinct because some string separates any two positions. They are therefore shattered by $\mathcal F$, a contradiction. This proves the inequality. $\square$

## Why the order is sharp

A universal fractional Helly order $k$ means that for each $\alpha>0$ there is a $\beta>0$ such that if at least an $\alpha$ fraction of the $k$-subsets of a family of $n\ge k$ sets intersect, some point lies in at least $\beta n$ sets. It suffices to consider finite ground sets, by keeping one point of each realized membership pattern.

With $k=r$ and uniform draws, the probability of all indices being distinct is at least $r!/r^r$. Thus we can take

```math
\beta=\frac{(\alpha r!/r^r)^{2^r}}{(d+1)r}.
```

For sharpness let $N\ge 2^d$, let $X$ consist of all subsets of $[N]$ of size at most $q$, and let $F_i$ consist of the points containing $i$. Every $k$ of these sets intersect for $1\le k\le q$, but the maximum depth is just $q$. Let $N$ tend to infinity. The VC dimension is exactly $d$. On $d$ points one can use all $2^d$ binary columns, since each row needs only $2^{d-1}$ indices. Shattering $d+1$ points would require at least $2^d$ indices in each row.

## The universal voting problem

Let $\mathcal C$ be any nonempty binary concept class of VC dimension at most $d$ on an arbitrary domain. Fix **any** well-order of the class before seeing the sample. For a finite realizable sample with input set $S$ and labels $y$, a set $U\subseteq S$ of probes specifies one voter for each realizable binary labeling of $U$, namely its first extension in the order. The labelings of $U$ used this way need not agree with $y$. A vote uses fixed nonnegative weights summing to one, and its error at $x$ is the total weight disagreeing with $y(x)$.

We ask for the least bound on the worst pointwise error for all such samples, when at most $s$ distinct voters may be used and $|U|$ must be bounded by some function of $d,s$ alone.

**Upper bound.** For $s\le q$ the bound one is immediate. Otherwise set

```math
\eta=\frac{1}{2(d+1)r\binom{s}{r}^{2^r}}.
```

For $T\subseteq S$ let $h_T$ be the first extension of the **true** labels on $T$. For any probability law on the nonempty $S$, the [VC epsilon-net theorem](https://doi.org/10.1007/BF02187876) gives a set $T$ of size at most $m=O((d/\eta)\log(2/\eta))$ meeting every error set of mass at least $\eta$. The error sets are

```math
E_h=\{x\in S:h(x)\ne y(x)\},\qquad h\in\mathcal C.
```

Taking symmetric difference with a fixed labeling preserves shattering on the sample. Thus their VC dimension is at most $d$, and $h_T$ has error mass below $\eta$ since its error set avoids $T$. The empty sample imposes no constraints.

Apply finite minimax to the zero-one error matrix of the finitely many $h_T$ with $|T|\le m$, against columns $x\in S$. The preceding paragraph bounds the best row against every mixture of columns. Hence a distribution on these rows has pointwise error at most $\eta$. This is the weak-learning step in the [Moran–Yehudayoff approach](https://arxiv.org/abs/1503.06960).

Draw $s$ independent rows from this distribution. By the intersection inequality applied to their error sets, the probability that some $r$ of the positions share an error is at most

```math
\binom{s}{r}\big((d+1)r\eta\big)^{1/2^r}
=2^{-1/2^r} \lt 1 .
```

Fix a successful list. No sample point has more than $q$ mistakes on the list, so equal weights give the claimed bound. Repetitions can be merged by adding their weights. Use the union of the selected $T$ as the common probe set, of size at most $sm$. Each selected $h_T$ is still first for its own trace on that union, because an earlier extension would agree on $T$ as well.

This also gives a message bound depending only on $d,s$. Send the union with its labels and one membership bit per retained input per list position. The decoder can sort the union by a fixed order on the domain and recover each $T$. This size estimate does not improve the known quadratic compression bounds.

**Lower bound.** Given any proposed probe budget $M$, use the membership class from the sharpness example with $N>Mq+1$ and $N\ge 2^d$. In any fixed order choose the last index $j$ as target. Use every point avoiding $j$ as a negative sample. On any $M$ or fewer probes the all-zero trace has a representative earlier than $j$, since the union of the probes covers at most $Mq$ indices. No positive trace can have representative $j$.

For any vote on at most $s$ members take a point consisting of the $q$ heaviest indices, or the whole support if smaller. It avoids $j$, and averaging shows its error is at least $\min(1,q/s)$. This proves sharpness, including against arbitrary weights. In particular $s=2q$ still allows a tie and $2q+1$ suffices for strict majority. $\square$

## Scope

The first-representative restriction matters. In the membership example a proper decoder can use one sample point and $d$ bits. If there is a positive point, encode the position of any consistent index inside it. Otherwise take the first index missed by the union of all negative points. Return the first index on an empty message if it is missed. In the other cases encode the predecessor of the first missed index by its position in a negative point containing it. The retained label tells the decoder whether to increment. Thus the vote obstruction concerns an intermediate construction in compression, and leaves the original message-size question open.
