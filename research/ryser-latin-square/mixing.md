# A three-column walk and completion of partial transversals

[ProofAtlas 485](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares) · [Issue 357](https://github.com/1337isnot1337/solved-conjectures/issues/357) · [Checks and examples](mixing-audit.md)

**Partial result.** A Latin square gives a walk on its rows by picking three columns and switching three cells. If this walk mixes in sufficiently few steps, every small partial transversal extends to a full one. The conclusion tolerates forbidden cells and applies at either parity of the order. The slow case includes all abelian group tables, which have a [different deletion theorem](resilience.md) at odd order.

Let $L$ be a Latin square of order $n$. Write $`P_i`$ for the bijection from rows to symbols in column $i$. The walk $T$ stays still with probability one half. Otherwise it applies

```math
P_j^{-1}P_kP_i^{-1}P_jP_k^{-1}P_i
```

to the current row, with $`i,j,k`$ independent uniform columns. Interchanging $i,j$ inverts the permutation. Thus $T$ is symmetric, has uniform stationary distribution, and has all eigenvalues in $`[0,1]`$.

**Theorem.** Fix $`0\le a\lt 1/12`$. Suppose $n$ is sufficiently large and the spectral gap of $T$ is at least $`n^{-a}`$. Write

```math
d=\left\lfloor\frac{n^{1-a}}{10^9\log n}\right\rfloor .
```

Delete the same number of vertices, at most $d$, in each of the row, column and symbol parts. Also forbid cells with at most $d$ forbidden cells through each vertex. The remaining triples have a perfect matching.

In particular every partial transversal of length at most $d$ extends, by deleting its vertices. Repeatedly forbidding the triples of full transversals already found gives at least $`d+1`$ disjoint ones with no initial deletions. All logarithms are natural.

## Relation to the pair walk

[Eberhard, Manners and Mrazović, Definition 7.1](https://arxiv.org/pdf/2209.02180v2#page=19) consider a walk $A$ on pairs of a row and a column. From $`(r,i)`$ it goes to $`(r',j)`$ where $j$ is uniform and $`P_i r'=P_j r`$. Choosing $j$ is equivalent to choosing the common symbol uniformly. Their Theorem 1.2 gives an asymptotic count under a small absolute bound on the nonconstant spectral radius.

The theorem here also applies whenever the lazy pair walk $`(I+A)/2`$ has gap at least $`n^{-a}`$. In fact, for any real function $f$ on rows put

```math
F_k(r,i)=f(P_i^{-1}P_k r).
```

Each $`F_k`$ has the mean and variance of $f$ under uniform measure. Substituting $`r=P_k^{-1}P_i x`$ into one step gives

```math
\langle f,(I-T)f\rangle
=\mathbb E_k \langle F_k,(I-A)F_k\rangle/2 .
```

The asserted comparison follows by the variational formula for the gap. Consequently in a sufficiently large square with **no** transversal, for every choice of the parts and each fixed $`a\lt 1/12`$ in the stated range, there is a mean-zero unit vector $f$ for which this average energy is below $`n^{-a}`$. Only these particular functions need to be tested.

## What one step exchanges

Call a set $B$ disjoint from two vertices $x,y$ of the same part a switch if both $`B\cup\{x\}`$ and $`B\cup\{y\}`$ can be perfectly matched. We always require allowed triples. First consider steps before imposing this restriction.

With initial row $x$, define

```math
u=P_i x,\quad r=P_k^{-1}u,\quad v=P_j r,\quad
s=P_i^{-1}v,\quad w=P_k s,\quad y=P_j^{-1}w .
```

The two lists of triples are

```math
(x,i,u),\ (r,j,v),\ (s,k,w)
\qquad\text{and}\qquad
(y,j,w),\ (r,k,u),\ (s,i,v).
```

For distinct columns, $`u,v,w`$ are distinct and $`r,s`$ are distinct from each other and from both endpoint rows. For example $`x=s`$ would imply $`u=v`$ and then $`k=j`$. These facts also follow directly by comparing each repeated incidence in the two lists. Thus the eight vertices other than the endpoints give a switch if $`x\ne y`$. Call the eight positions auxiliary positions. The lazy stay has none.

Here are two distributional facts for a nonlazy draw, including draws with repeated columns.

1. Given any fixed start, each auxiliary position is uniform in its part. Indeed $u$ is uniform, $r$ is uniform on varying $i$ for fixed $k$, and given $`i,k`$ the choice of $j$ makes $v$, then $s$, then $w$ uniform. The same assertion holds starting in reverse. The reverse step interchanges the two lists, with $`i,j`$ and $`r,s`$ interchanged and $`u,w`$ interchanged.
2. With uniform initial row, each of the six triples is a uniform cell. Conditional on the columns, each row position is a permutation of the initial row.

## Joining correlated endpoints without collisions

Put $`\ell=\lceil 10n^a\log n\rceil`$. At every time $`m\ge\ell`$, every transition probability is between $`1/(2n)`$ and $`2/n`$. Indeed the entrywise error from uniform is at most $`(1-n^{-a})^\ell`$ by the spectral theorem.

**Switch lemma.** For any two distinct vertices in one part, and any additional set $D$ of at most $`10d`$ vertices disjoint from them, there is a switch of size at most $`50\ell`$ avoiding $D$. Here the square has at most $d$ forbidden cells per vertex as in the theorem. We work in the full square and put any vertices to avoid in $D$.

First take the requested vertices in the symbol or column part. Choose a uniform vertex $b$ in the other of those two parts. Pair each requested vertex with $b$ to give a triple, determining two distinct rows $`x,y`$. Each row is marginally uniform. They can be highly dependent. The chance that $b$ hits $D$ or either of these two triples is forbidden is at most $`(|D|+2d)/n`$. Keep the choice unconditioned in the probability estimates below.

Given $b$, sample the walk from $x$ for $`4\ell`$ steps conditioned to end at $y$, retaining the columns drawn at each step. We use three elementary comparisons.

* The first $`3\ell`$ steps have probability density at most four relative to an ordinary walk from $x$. The ratio at a history is the probability of reaching $y$ from its last state in $`\ell`$ steps divided by $`T^{4\ell}(x,y)`$.
* The same holds for the last $`3\ell`$ steps read backwards from $y$, by the inverse rule.
* The first $`\ell`$ steps and the last $`\ell`$ steps read backwards have joint density at most four relative to **independent** walks from $x,y$ conditional on $b$. The intervening transition now has length $`2\ell`$.

In the first comparison, after averaging over $b$ the reference walk starts uniformly. The same is true in reverse in the second comparison. Thus in either reference walk every state is uniform and every listed triple is uniform. Two auxiliary positions at distinct times in the same part coincide with probability $`1/n`$ conditional on both steps being nonlazy, by exposing the earlier history first. An auxiliary row equals any specified earlier walk state with the same bound. For a later state read backwards under the stationary law. At its own step, both endpoints are excluded by distinctness of the columns. Across the two short end segments, the third comparison suffices since a fresh auxiliary position is uniform even conditional on its starting row. These comparisons cover every pair of times. They also allow us to avoid $b$ at all auxiliary positions, since $b$ is fixed given the original choice and we have uniformity from a fixed start in either direction.

For clarity, the following union bounds suffice.

* Repeated columns in one draw cost at most $`3/n`$ per nonlazy draw before the density factor. Each walk state or auxiliary position must avoid $D$ and each auxiliary position must also avoid the two requested vertices and $b$. Use $`(|D|+3)/n`$ per position in the comparisons, bounding the hit on $b$ separately by conditional uniformity. Each listed triple costs at most $`d/n`$ for being forbidden.
* There are at most $`40\ell`$ positions including states. For collisions between auxiliary positions of different steps or between an auxiliary position and a state, the preceding bounds give total cost at most $`4(40\ell)^2/n`$.
* Including the two original triples, all these bounds sum to at most
  $`10^4(\ell(d+|D|+1)+\ell^2)/n\lt1`$
  for large $n$, by the choices of $d$ and $`\ell`$.

Walk states may repeat. Take a successful sample and erase loops to obtain a simple path from $x$ to $y$. All retained steps keep their original endpoints and disjoint auxiliary sets. The union of these sets and the internal path states switches $x$ with $y$, by choosing all the first lists along the path, or all the second lists. Adjoin both endpoint rows and $b$ to this union. To use a requested symbol or column, take its original triple with $b$ and switch in the **other** endpoint row. This proves the lemma in these parts with size at most $`36\ell+3`$.

For two requested rows choose a column outside $D$ giving two symbols outside $D$ and two allowed triples. At most $`3|D|+2d`$ columns are excluded. Switch those two symbols by the preceding proof, avoiding also the requested rows and the chosen column. The same bounds work with $`10d+3`$ excluded vertices. Adjoining the column and both symbols finishes the switch and respects the stated size.

## From switches to a transversal

Choose $`2a\lt b\lt 1/6`$, $`M=\lfloor n^{1-b}\rfloor`$ and $`t=\lfloor n^{2/3}\log^6 n\rfloor`$. We will use

```math
M\ell=o(d),\qquad t=o(M^2/n),\qquad t=o(M).
```

**Flexible vertices.** Choose a set $Q$ of $M$ surviving vertices per part so every surviving vertex has at least $`M^2/(10n)`$ allowed triples into the other two sets. For example, sample the surviving vertices independently with probability $`M/(2n)`$. Through a fixed vertex at least $`n-3d`$ surviving allowed triples use disjoint pairs in the other parts. Thus the count concentrates by Chernoff bounds, simultaneously at all vertices. With high probability each part has at most $M$ sampled vertices. Enlarge to $M$.

**Reserve.** We apply the [same robustly matchable template](resilience.md#covering-the-unspent-pairs) as in the local deletion theorem, now to single vertices. Put $`h=M-2t`$. In each part restrict $`Y'`$ to exactly $M$ positions before embedding, possible since $`h\le M\le2h`$. Delete the other positions and their incident edges. Identify the retained positions with the flexible vertices. Take $Y$ of size $`2h`$ disjoint from these, all surviving. The left set of size $`3h`$ can still be matched to $Y$ and any $h$ flexible vertices, so no left vertex is isolated. Reserve exactly these $`2h+M`$ right vertices per part.

For each left vertex with distinct neighbors $`v_1,\ldots,v_j`$ in the same part, $`1\le j\le100`$, choose a fresh vertex $u$ in a second part giving allowed triples $`(v_i,u,w_i)`$ with fresh vertices $`w_i`$ in the third part. They are automatically distinct. If $B$ vertices are unavailable, at most $`B+j(B+d)`$ choices are excluded. Now take switches between $`w_i,w_{i+1}`$ for all $`i\lt j`$. Avoid all previously reserved or removed vertices other than the two endpoints and reserve the auxiliary sets disjointly. To absorb $`v_k`$ take its triple with $u$, and let the switches before $k$ use their first endpoint and those from $k$ onwards their second. This matches precisely the new auxiliary vertices, including $u$ and all $`w_i`$, together with $`v_k`$.

The number reserved over all left vertices and right sets is $`O(M\ell)=o(d)`$, so even counting the removed vertices we have $`B\le 4d`$ for large $n$. This justifies every choice. Denote the resulting reserve by $R$. When any $`2t`$ flexible vertices per part are spent, the templates cover the rest of $R$, since exactly $h$ flexible vertices remain in each part. In particular $R$ is balanced.

**Almost perfect matching.** On the surviving vertices outside $R$ every vertex has lost at most $`3d+|R|=o(n)`$ incident triples. Use the [fractional correction and independent sampling](resilience.md#finding-an-almost-perfect-matching-outside-the-reserve). That argument uses only the Latin property and equal sizes, so it gives a linear three-uniform hypergraph with degrees $`n/2+O(\sqrt{n\log n})`$. By [Molloy and Reed, *Near-optimal list colorings*](https://onlinelibrary.wiley.com/doi/10.1002/1098-2418%28200010/12%2917%3A3/4%3C376%3A%3AAID-RSA10%3E3.0.CO%3B2-0) the edges partition into at most

```math
n/2+O(n^{2/3}\log^4 n)
```

matchings. Here we use identical lists and the bound for linear hypergraphs of uniformity three. Summing degrees in one part and dividing by this upper bound gives a matching missing at most $`O(n^{2/3}\log^4 n)`$ vertices per part. Trim it to leave exactly $t$ in each part.

**Completion.** Cover each of the $`3t`$ holes separately by a triple using two as yet unspent flexible vertices from the other parts. At most $`6t`$ options at a hole are excluded by earlier choices, since each previously used vertex excludes at most one triple there. This is below $`M^2/(10n)`$ for large $n$. Exactly $`2t`$ flexible vertices in each part are now spent. Use the reserve property to finish.

## A necessary bottleneck of linear size

Small exceptional sets cannot by themselves account for failure of the theorem's conclusion. More precisely, if the conclusion fails then **some set $S$ of between a quarter and half the rows** satisfies

```math
\sum_{x\in S,\ y\notin S} T(x,y)\ \le\ \sqrt{2}\,n^{1-a/2}.
```

This also holds for any choice of the three roles, since the conclusion is symmetric. In particular, for any fixed $`a\lt1/12`$ with $`a>0`$, a counterexample of sufficiently large order to Ryser's conjecture must have such a balanced cut. In contrast, a tiny isolated component already makes the spectral gap zero.

**A large subset suffices.** On a set $U$ of at least $`3n/4`$ rows keep the same walk, making any proposed step out of $U$ a stay with no auxiliary positions. The resulting walk is symmetric and lazy. If it has gap at least $`n^{-a}`$, the theorem still holds. Only the switch lemma requires explanation.

Choose the same uniform $b$, but count as failure if either endpoint falls outside $U$. This costs at most $`1/2`$. For the other choices use the conditioned walk on $U$, with the same three comparisons and $`|U|`$ replacing $n$ in the transition bounds. The reversed accepted steps still exchange the two lists. For each fixed start a specified auxiliary position on an accepted step hits any fixed vertex with probability **at most** $`1/n`$, counting rejection as no hit. This follows by comparison with the proposal before rejection. In particular, one must not condition the proposal on acceptance.

For either one-ended comparison the starting measure, counting just choices of $b$ with both endpoints in $U$ and **without renormalizing**, has each atom at most $`1/n`$. This is dominated by the uniform stationary measure on $U$. In the stationary walk the bounds on hitting a set with a state or on hitting forbidden cells with a listed triple increase by at most $`n/|U|`$, by comparison to a proposal from the full uniform distribution. Reversing the stationary walk handles later states as before. For the comparison across the two ends use the fixed-start bounds for independent proposals. Thus the former error bound may be doubled, in addition to the cost $`1/2`$. The sum is still below one for large $n$. This proves the assertion on $U$.

**Pruning.** Start with all rows and, while more than $`3n/4`$ remain, consider the reflected walk on those rows. Under failure of the conclusion its gap is below $`n^{-a}`$. The easy direction of the cut estimate we need is as follows. Take a nonconstant second eigenvector and use the positive or negative part $g$ supported on at most half the states, choosing the sign with nonempty support. Its energy is at most the gap times $`\sum g^2`$ in counting measure. Indeed an edge difference of $g$ squared is at most its product with the difference of the signed eigenvector. For the current matrix $P$, integrate the outgoing weights of the level sets $`\{g^2>t\}`$ over $`t\ge0`$. This gives

```math
\frac12\sum_{x,y}P(x,y)|g(x)^2-g(y)^2|
\le
\left(\frac12\sum_{x,y}P(x,y)(g(x)-g(y))^2\right)^{1/2}
\left(2\sum_x g(x)^2\right)^{1/2}.
```

The integrated size is $`\sum g^2`$. Thus some nonempty level set has outgoing weight at most $`\sqrt{2}n^{-a/2}`$ times its size. This works for a disconnected walk as well, taking a mean-zero eigenvector.

Remove that set and continue. At termination at least $`n/4`$ and at most $`5n/8`$ rows have been removed, since the final cut takes at most half the then remaining rows. The total weight from the removed to the remaining rows is bounded by the sum charged at the cuts. Taking the smaller side gives the claimed $S$.

Equivalently let $`f=1_S`$ in the pair-walk formula. For each $k$, the array $`F_k`$ has exactly $`|S|`$ ones in **every** row and column by the Latin property. Averaged over $k$ and a uniform step of $A$ from stationarity, the probability this bit changes is at most $`4\sqrt{2}n^{-a/2}`$. This is a necessary approximate symmetry. We have no argument forcing an exact quotient from it.
