# Prefix splicing and order thresholds for antipodal paths

The [antipodal path route](antipodal-chain-counts.md) would settle Erdős #86 if the maximum fraction of accepted shortest paths in square-free cubes had exponential rate one half. Pairwise conflicts between permutations alone leave a strict gap. A stronger consequence of prefix splicing closes that gap when the paths all use the same alternating comparison pattern.

## Pairwise conflicts allow rate $2/\pi$

Two permutations conflict if they agree on the prefix set at some rank, use opposite orders of the same two coordinates immediately afterward, and then agree on the next prefix set. Two paths in a square-free subgraph cannot conflict, even if they have different prefixes and suffixes away from the common square.

All alternating permutations $\pi_1<\pi_2>\pi_3<\cdots$ are mutually nonconflicting. The strict comparison at a fixed rank prohibits one of the two orders of whatever same pair occurs there. The fraction of all such permutations has exponential rate $2/\pi$, as can be seen directly from independent uniform labels. For length $2k+1$, condition on the odd positions of a sequence of independent uniform variables. Each even position must exceed the two adjacent odd positions. Replace each odd variable by one minus itself. Then the probability of the whole pattern is $\langle 1,K^k1\rangle$ for the integral operator with kernel $K(u,v)=\min(u,v)$ on $`[0,1]`$.

The function $f(u)=\sin(\pi u/2)$ satisfies $Kf=(4/\pi^2)f$. This follows by differentiating the integral twice, with zero value at zero and zero derivative at one. Since $0\le f\le1$, the pattern probability is at least $(4/\pi^2)^k\langle f,f\rangle=(4/\pi^2)^k/2$. For the upper bound, the inequality $2ab\le a^2+b^2$ applied to $g(u)\sqrt{f(v)/f(u)}$ and $g(v)\sqrt{f(u)/f(v)}$ gives $`\langle g,Kg\rangle\le (4/\pi^2)\|g\|_2^2`$. The kernel is positive semidefinite by writing $\min(u,v)$ as the integral of the product of the two indicators for a common lower bound. Hence the probability is at most $(4/\pi^2)^k$. The even lengths lie between the neighboring odd lengths, giving the same exponential rate.

Consequently a bound on the size of a pairwise nonconflicting family cannot give rate one half. Splicing can destroy alternation: the paths $164523$ and $461325$ have the same first three labels as a set, but the splice $164325$ fails the comparison between positions three and four. The proof below gives a quantitative separation in growing dimension.

## Splicing forces a threshold at each relevant vertex

Orient edges from the empty set toward the full set, and keep only those used by some accepted shortest path. Suppose every accepted path has the same prescribed directions of its consecutive comparisons in a fixed global order on the coordinate labels. The comparisons may alternate, or their signs may be a different fixed sequence by rank.

At a prefix set $S$, let $A_S$ be its incoming directions among the retained edges and $B_S$ its outgoing directions. Since prefixes and suffixes can be spliced freely at $S$, every element of $A_S$ can immediately precede every element of $B_S$ on some accepted path. Thus either all of $A_S$ is below all of $B_S$ in the label order, or the reverse holds, as prescribed at that rank. There is a threshold at $S$ separating the two sets. An empty set poses no restriction. The threshold value may vary arbitrarily across vertices.

## A weighted transfer bound with labeled vertices

Partition the $t$ directions into nonempty classes of sizes $n_i$, and put $q_i=n_i/t$. A class is mixed at a vertex $S$ when it contains both an incoming and an outgoing retained direction at $S$. Define

```math
\xi=\max_S\sum_{i:\,i\text{ mixed at }S}q_i,\qquad
\beta=\frac{1+\xi}{2}.
```

For any edge set with this partition, the retained fraction $m$ of antipodal paths satisfies

```math
m\le \frac{(t+1)(1+1/t)^t\,\beta^t}
{\Pr\{N_i=n_i\text{ for all }i\}},
```

where $N_i$ are the counts from $t$ independent class draws of probabilities $q_i$. The rule can distinguish all individual directions within a class. Only the aggregate incidence condition enters the bound.

For a vertex $S$ write $s_i$ for the number of its elements in class $i$. On the directed cube put transition weight $q_i/(n_i-s_i)$ on each retained upward edge in class $i$. Missing edges have weight zero. Let $B$ be this matrix. It samples a class and then a uniform unused coordinate in that class, with the run failing if the class is exhausted or the edge absent. Conditioned on the exact class counts, the input coordinate permutation is uniform: the class word is uniform with those counts, and the ordering within each class is uniform. Therefore the entry of $B^t$ from the empty set to the full set is $m$ times the conditioning probability.

Use the positive vertex weight

```math
\pi(S)=\prod_i\binom{n_i}{s_i}^{-1}.
```

The adjoint of $B$ in this weighted inner product has downward transition weights $q_i/s_i$ on the reversed retained edges. Indeed, for an upward edge in class $i$, the ratio of its tail's weight to its head's weight is $(n_i-s_i)/(s_i+1)$. At any state each class contributes at most $q_i$ to each direction of the symmetric row sum. If it is not mixed, it contributes in only one direction. Thus $`B+B^*`$ has weighted row sums at most $1+\xi$. By the quadratic form inequality for a weighted symmetric nonnegative matrix, $`\langle v,Bv\rangle_\pi\le\beta\|v\|_\pi^2`$ for real $v$.

As in the [block-count calculation](antipodal-chain-counts.md#block-count-rules-have-chain-rate-one-half), the inverse of $\theta I-B$ for $\theta>\beta$ has norm at most $1/(\theta-\beta)$, by Cauchy–Schwarz applied to its quadratic form. The inverse expansion is a finite sum of nonnegative powers of $B$. Both endpoints have weight one, so their entry in the expansion gives $`(B^t)_{\emptyset,[t]}\le\theta^{t+1}/(\theta-\beta)`$. Take $\theta=\beta(1+1/t)$ to get the displayed bound.

The conditioning probability is $`\Pr\{N_i=n_i\}=t!\prod_i q_i^{n_i}/n_i!`$. Stirling's bounds give

```math
-\log\Pr\{N_i=n_i\}\le O(r)+\tfrac12\sum_i\log n_i
\le O(r)+\tfrac r2\log(t/r)
```

for $r$ classes. Hence partitions with $r=o(t)$ and $\xi=o(1)$ give exponential path rate at most one half.

## A bound using degree along the retained paths

The maximum over states in the definition of $\xi$ can be replaced by a factor accumulated on each path. Write $d(S)$ for the row sum of $`B+B^*`$ at $S$, using $d(S)=1$ for a zero row. Let $\mathcal P$ denote a uniform coordinate permutation, let $S_j$ be its prefix sets and let $I$ indicate that all its edges are retained. Then

```math
\mathbb E\left[I\prod_{j=1}^{t-1}d(S_j)^{-1}\right]
\le \frac{(t+1)(1+1/t)^t\,2^{-t}}{\Pr\{N_i=n_i\}}.
```

To see this, multiply each entry of $B$ from $S$ to $T$ by $1/\sqrt{d(S)d(T)}$. The symmetric weighted quadratic form of the resulting matrix is bounded by one half of the identity. Indeed, on its symmetric part apply $2ab\le a^2+b^2$ to $v(S)/\sqrt{d(S)}$ and $v(T)/\sqrt{d(T)}$ and sum with the reversible weights. Each $d(S)$ cancels the row sum at $S$. Use the same nilpotent inverse estimate as before with $\beta=1/2$. The product of the new weights along a path is the displayed product times an endpoint factor $`1/\sqrt{d(\emptyset)d([t])}`$, which is at least one since the endpoints can only have one incident direction of transition for each class. This proves the inequality.

In particular, if the retained fraction is $m>0$, Jensen's inequality in the law conditioned on $I=1$ gives

```math
\sum_{j=1}^{t-1}\mathbb E\bigl[\log d(S_j)\mid I=1\bigr]
\ge \log(2^tm)+\log\Pr\{N_i=n_i\}-\log((t+1)(1+1/t)^t).
```

For a sequence with $m\ge (1/2+\epsilon)^t$, every partition into $o(t)$ classes must therefore have an average of at least $\log(1+2\epsilon)-o(1)$ for this logarithmic degree along a uniform retained path. Since $`d(S)\le1+\sum_{i:\,i\text{ mixed at }S}q_i`$, the same lower bound applies to the mean mixed mass. This gives a requirement for above-half path growth involving the sampled paths themselves. It does not require each vertex to obey a uniform condition.

## Applying the bound to order thresholds

Use consecutive intervals in the fixed coordinate order as classes, with sizes differing by at most one. At a vertex with one separating threshold, only the class straddling its threshold can be mixed. This gives $\xi\le1/r+1/t$. With $r$ of order $\sqrt{t/\log(t+1)}$, the path fraction is at most $2^{-t}\exp(O(\sqrt{t\log(t+1)}))$. That gives sharp rate one half for the alternating pattern: the alternating two-class construction uses the first half of the labels as the low class and the second half as the high class. The proof permits thresholds to depend on the entire vertex and applies even when the edge rule is not determined by class counts.

More generally, the order may be divided at each vertex into at most $s+1$ intervals, each allowing only incoming or only outgoing directions at that vertex. At most $s$ classes can be mixed. If $s=o(t)$, take a number of classes much larger than $s$ and still $o(t)$. The same half-rate bound follows.

There is also a direct edge-density bound for the usual alternating threshold rule. At an even-weight vertex, outgoing directions must have low labels and incoming directions high labels, according to that vertex's threshold. At an odd-weight vertex the roles reverse. With $D_S(j)=\sum_{i\le j}(1-2\mathbf 1_{i\in S})$, the number of potentially incident edges allowed by the threshold after position $j$ is $t/2+D_S(j)-D_S(t)/2$ in the first case and $t/2-D_S(j)+D_S(t)/2$ in the second. For uniform $S$ the walk $D_S$ has fair independent increments, so its expected maximum absolute value is at most $2\sqrt t$ by the square-integrable martingale maximal inequality. The expected absolute terminal value is at most $\sqrt t$. Thus the edge density is at most $1/2+5/(2\sqrt t)$, uniformly over all such threshold choices.

## Ordered parity selectors with few comparisons

There is a different half-rate bound for a family that need not have order thresholds. Label the directions $1,\ldots,t$. In direction $i$, choose a set $D_i$ of labels larger than $i$, and a Boolean function $g_i$ of their bits. Retain an upward edge from $S$ in direction $i$ if $(|S|+1)\bmod2=g_i(S\cap D_i)$. This is square-free: on a square with directions $i<j$, the two edges in direction $j$ have opposite rank parities and read the same $D_j$ bits. Let $b=\max_i|D_i|$. If $b=o(t)$, the retained shortest paths have fraction at most $2^{-t}\exp(o(t))$, with no restriction on the functions $g_i$.

Write $P_i$ for the position of label $i$ in a uniform direction permutation. Retention means that the parity of $P_i$ equals $g_i$ evaluated on the subset of $D_i$ that precedes it. Partition the positions into $r$ consecutive intervals with sizes as equal as possible. First reveal for each label which interval contains its position. Call a label exceptional if some label in its query set has the same interval, and let $Z$ count those labels. For every other label its queried comparisons are already determined, so its required parity is fixed by the interval assignments.

Conditioned on the interval assignments, positions within each interval are shuffled uniformly. Their parity bits have the law of independent fair bits conditioned on the exact number of even positions there. Each such conditioning event is a central binomial atom, of probability at least the reciprocal of one plus the interval size. Their joint cost is therefore $\exp(o(t))$ whenever $r=o(t)$. Ignoring constraints on exceptional labels, the conditional probability of retaining the whole path is at most $2^{-(t-Z)}\exp(o(t))$, uniformly in the interval assignments.

The assignments of labels to intervals can themselves be sampled independently with probabilities proportional to the interval sizes and then conditioned on the exact counts. This conditioning too costs $\exp(o(t))$ for $r=o(t)$, by the multinomial estimate. Before conditioning, reveal the intervals in decreasing order of label. At label $i$ every interval of a queried label is already known. The conditional probability that $i$ is exceptional is at most $b(1/r+1/t)$. The product rule for conditional expectations gives

```math
\mathbb E 2^Z\le \bigl(1+b(1/r+1/t)\bigr)^t.
```

Choose $r=o(t)$ with $b/r=o(1)$, for example of order $\sqrt{t(b+1)}$. Substituting in the conditional probability bound proves the claim. If the selector can inspect an arbitrary fraction of the larger labels, this proof gives no half-rate estimate. In the cube edge count, the model still has density at most $1/2+1/(2t)$, since for any direction other than the first, flipping a smaller bit toggles retention.

The unrestricted path problem still requires control for arbitrary incoming and outgoing direction sets. Square-freeness enforces splicing and pairwise conflicts, but no common order that separates those sets at each vertex is known.
