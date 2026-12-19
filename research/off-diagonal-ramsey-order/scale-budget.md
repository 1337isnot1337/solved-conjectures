# Off-diagonal Ramsey numbers for four vertices with a smaller iterated-logarithm loss

**Proposed partial bound, 12 December 2026.** For some $c>0$ and all sufficiently large $t$,

```math
 r(4,t)\ \ge\ c\,\frac{t^3}{(\log t)^2(\log\log t)^{9/2}} .
 \tag{1}
```

The [general argument](proof.md) gives exponent $6$ on the last factor at four vertices. The remaining question in [#1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531) asks for exponent zero. The proof here builds on the papers and techniques credited in [sources](sources.md), especially the flag construction of Bradač and the marking, entropy and geometric methods of OpenAI (OAI).

The main change is to track the logarithm of a marginal size through successive descriptions of the **same positions**. At a scale where many positions are available, one can choose a pair of representatives with small entropy deficit and nearly equal size parameters. A [variance estimate](local-pairs.md) then lowers the cost of describing the pair. At a scale with few positions, the expensive description can be charged to a bounded number of intervals covering each point of the scale axis. Positions in too many such intervals are dropped. Stability of the marginal size parameter lets us pay for these deletions cumulatively over the entire proof.

## 1. Stream and iteration

Use Section 1 of the [general argument](proof.md) with $d=3$, $q$ prime, $\sigma=\log q$, $Y=\log\sigma$, $N=\lfloor q^3\sigma\rfloor$ and

```math
 \lambda\to\infty,\quad \lambda\le\log Y,\quad
 \kappa=Y^{3/2}\lambda^{12},\qquad k=\lfloor q\sigma\kappa\rfloor .
```

The graph of the stream of incident flags on projective three-space has an edge at $i<j$ if $a_i\perp b_j$ and $a_j\not\perp b_i$. It is $K_4$-free. As before, condition once on the event that every annihilator rectangle has at most $C\sigma$ entries. Assume each such stream has a consistent $k$-tuple and choose one. Every later random subsequence $F$ of length $n$ has

```math
 H(F)\ge 3\sigma\,\mathbb E n+\mathbb E\left[n\log\frac{n}{C q\sigma}\right]-\log 2.
 \tag{2}
```

We use the contexts of Section 2 of the general argument. A message of entropy at most $\Lambda$ gives the length and a domain of at most $q^3 e^\Delta$ flags per slot. Let $D$ **upper bound** $1+\Lambda/k+\Delta/\kappa$. Initially $\Lambda=0$, $\Delta=3\sigma$, $D=1+3\sigma/\kappa$. At each step put

```math
 K=DY,\qquad P=K\lambda,\qquad
 m=\lceil qK\lambda^4\rceil,\qquad T=\lceil qK\lambda^2\rceil .
 \tag{3}
```

We will get a new subsequence and a new context, decodable without the old one, with

```math
 \Delta'\le C P,\qquad \Lambda'\le Ck+O(kD/\lambda^3).
 \tag{4}
```

The expected loss per step is $O(k/Y)$, **plus** the deletions at sparse scales described in [the tree argument](pivot-tree.md). Those extra deletions total $O(k/\lambda^2)$ over all steps, path by path.

Accordingly we use the deterministic schedule $`D'=C_*+D/\lambda`$ for a large fixed $`C_*`$, stopping once $`D\le 2 C_*`$. Indeed $P/\kappa=D/(\sqrt Y\lambda^{11})$. The number of steps is $O(1+Y/\log\lambda)=o(Y)$, so throughout $D\le C\sigma/\kappa$, $Y\le K$, $\lambda^2 K=o(\sigma)$ and the final expected length is at least $k/2$. We specify the schedule in advance. In particular at every noninitial step the preceding $P$ is at most $\lambda^2 K$.

## 2. Blocks and a common vector of representatives

Use the two marking scans in Section 2 of the [general argument](proof.md). Keep the former context, rank and type masks and the expensive slots with their flags as the temporary history $\theta_0$. There are at most $Cq\sigma$ expensive slots and they will be dropped. Each remaining slot has log domain size at most $J=3\sigma+C$. The total expected joint deficit, also for any subtuple determined by this history, is at most $CkD$ by (2) and the entropy bound on $\theta_0$. The same calculation gives

```math
 H(F)\le 3\sigma\,\mathbb E n+CkD.
 \tag{5}
```

Use the **original orientation for every class**. For a poor slot in reversed orientation, interchange the two marginal bounds in (5) of the general argument, replacing $u$ there by $4\sigma-u$. Thus all reciprocal slots have domains for their first and second endpoints of sizes at most

```math
 A_i=C_0 e^{4\sigma-u_i},\qquad B_i=C_0 e^{u_i},
 \qquad \sigma\le u_i\le 3\sigma .
 \tag{6}
```

This uses the poor scan, or the two popular bounds when their ranks sum to at most four. Group them solely by the open and integer bands of Section 2 with boundary width $10K$. In particular the open classes lie in $(\sigma+10K,2\sigma-10K)$ and $(2\sigma+10K,3\sigma-10K)$. Keep the high classes with ranks $r+r'>4$ separately. In these classes the numbers of partners per second and first point are at most $2q^{3-r}$ and $2q^{3-r'}$ respectively. One of $r,r'$ equals three.

In each class keep the chronological order and split into disjoint blocks of $m$ positions, dropping the last incomplete block. There are at most $k/m=O(\sigma\sqrt Y\lambda^8/D)\le\sigma^2$ full blocks in all, and $m=O(k/Y)$. Work separately in each of the bounded number of classes.

In a single pass run the exposure calculation of [Section 3](proof.md#3-two-passes-and-vector-exposure), using every block as a guard. Choose one unused position per block in each of $T$ rounds, with uniform independent choices across blocks. Fix a deterministic round $s\le T$ with the bounds (6) of that section, using $T=o(m)$. In detail, at the history $\theta$ just before round $s$, with fresh positions $E$, write

```math
 \delta_i=J-H_\theta(F_i),\qquad
 I_i=I_\theta(F_i;F_{E\setminus\{i\}}),\qquad
 I_{ij}=I_\theta(F_i;F_j).
```

For the unexposed indices and the fresh indices, respectively,

```math
 \mathbb E\sum_i(1+\delta_i+T I_i)\le CkD,\qquad
 \mathbb E\sum_{i\in E}(1+\delta_i+T I_i)\le CkD/m .
 \tag{7}
```

The estimates follow by telescoping the expected decrease of total correlation and omitting an index's own block representative in the selection estimate. All information quantities refer to the history and indices before the fresh values are seen.

Run **two coupled passes**, both starting at $\theta_0$. In each block choose two disjoint ordered samples of $s-1$ indices and then one common fresh representative among the others, all uniformly without replacement. This is possible since $2T<m$. Each pass alone has precisely the experiment just analyzed. The histories are distinct and $E$ is common. A position is unexposed in at least one pass. For each target we use a pass in which it is unexposed. We bound losses by sums over *all* eligible targets in each pass. We never assert that a flag still has its one-pass conditional law when the other history is known.
## 3. Trimming and the open classes

Use the good endpoints and cores of Section 4 of the [general argument](proof.md). On open bands apply its maximum trim (9) against **all** earlier or later fresh representatives, in the appropriate direction. Retain both endpoints only on joint success. On integer and high classes impose just the good-endpoint conditions. We can also discard actual atoms heavier than $e^K q^{-3}$, including on the representative laws used for sampling. Call the remaining events retained. By the entropy tails there and (7), the expected sum of removed probabilities is at most

```math
 Ck(e^{-K}+D/K+q\lambda D/T)=O(k/Y)
```

and the expectation over representatives only is $O(k/(Ym))$. For the maximum trim, a conflict with any member of the fresh vector is forbidden under the actual law, so its probability under the product of the target marginal with the vector marginal is at most $C I_i$. At a good open-band endpoint, the core dimensions force a fixed positive conditional probability of conflict on every incident pair of good endpoints. Taking the maximizing representative before drawing the vector supplies (9) without a factor for the number of blocks. This uses the common orientation of the band.

A representative $i$ is usable if in **both** passes its retained probability is at least $.9$, and

```math
 z_i=1+\delta_i^{(1)}+\delta_i^{(2)}\le K/C_1,\qquad
 q(I_i^{(1)}+I_i^{(2)})\le\lambda^{-2},
 \tag{8}
```

where $C_1$ is a sufficiently large fixed constant. Remove blocks with unusable representatives. Their expected total length is $O(k/Y)$ by (7) and $q\lambda^2D/T\le1/Y$. In every retained block drop target positions of retained probability below $.8$ in their assigned pass, and positions failing their retained event. The expected number is $O(k/Y)$ by the one-pass estimates, regardless of the assignment rule.

### Refined supports for open representatives

At each usable open representative one can use the smaller deficit $O(z_i)$ in the marginal atom caps. Indeed, apply the heavy-atom and marginal tail estimates of Section 4 of the general argument at threshold $C_2 z_i$ instead of $K$, for a sufficiently large constant $C_2$. These estimates need only the domain (6) and the marginal deficit. After intersecting the retained law with these trims at least $.8$ mass remains and the atoms on the two sides are at most $e^{C_3 z_i}/A_i$ and $e^{C_3 z_i}/B_i$ up to fixed factors. We take $C_1$ in (8) large after the other constants.

In each pass separately use independent inclusion as in [Section 5](proof.md#5-open-bands-and-a-balanced-tree) to obtain sets $S_i,T_i$ of first and second points with

```math
 \log |S_i|=4\sigma-u_i+O(z_i),\qquad
 \log |T_i|=u_i+O(z_i).
 \tag{9}
```

For example scale the normalized first marginal by $c A_i e^{-C_4 z_i}$ and use those values as inclusion probabilities, where $C_4>C_3$. The ratio of the expected size to $q$ is at least $e^{8K}$ for large $q$ by the open-band margins and the choice of $C_1$. Use a binomial tail bound for the size and for every opposite point with hit probability $O(1/(q\lambda))$ into that marginal, then take a union bound over the entire projective space. Choose any successful supports. Thus **every** retained second endpoint strictly later than $i$ has incidence fraction $O(1/(q\lambda))$ into $S_i$, and the dual statement holds for $T_i$. This applies also to the supports of other usable representatives, all in the specified pass.

For any usable $i<j$ the two support sets $S_i,T_j$ are sparse, so mixing and (9) give

```math
 u_j\le u_i+C(z_i+z_j).
 \tag{10}
```

In block order put $b_i=\max_{j\ge i} u_j$ over the usable representatives. Thus $b_i$ is nonincreasing, $0\le b_i-u_i\le CK$ and the list is common to both passes.

### Transferring a block label to targets

Discard the first and last usable blocks. For each interior one with adjacent usable representatives $l,j$ discard its targets if $u_l-u_j>C_5 K$ for a large constant. There are $O(\sigma/K)$ such blocks. This follows by summing the decreases $b_l-b_j$ (each elementary decrease occurs at most twice), since $b-u=O(K)$. Their cost in slots, including the ends, is $O(m\sigma/K)=O(k/Y)$.

At any remaining target $v$ in block $i$, the support of retained second endpoints in its pass has size at least $c B_v e^{-6K}$ by retention probability and the marginal atom bound. It is sparse into $S_l$. Likewise its first support has size at least $c A_v e^{-6K}$ and is sparse into $T_j$. Mixing gives $u_v\le u_l+O(K)$ and $u_v\ge u_j-O(K)$. In particular

```math
 |u_v-b_i|\le CK.
 \tag{11}
```

This compares labels on real slots, even for a target whose own representative was chosen using a different history. We will use the labels of all usable blocks as potential donors. A later decision to drop their targets need not remove the donors.

## 4. Positions near the integer sizes

For use with the integer and high classes, take the retained flag law of any usable representative in a given pass, normalized to mass one. Its joint atoms are at most $2e^K q^{-3}\le q^{-11/4}$. The [high-hit test](high-hit.md) applies with a sufficiently small fixed positive constant $c_0$ and with its parameter $H=Y$. It costs $O(qY\sigma)$ bits. For every target seeing hits at rate at least $c_0/q$ from this representative and conflicts at rate at most $c_0/(100q)$ it gives a cap of size at most $C q^3 e^Y$ with pointwise failure $O(e^{-cY})$. We use the test in either orientation.

The condition about conflicts can be imposed for **all** possible usable representatives of the pass at once. For a target flag take the maximum conditional probability of a forbidden edge with a fresh representative in the appropriate direction, each evaluated under its one-pass marginal before normalization. The maximum is at most the conditional probability of a conflict with the entire fresh vector, leaving its internal correlations intact. Its expectation is at most $C I_v$ as in Section 3. Normalization costs at most a fixed factor. Thus the expected loss from imposing this condition is at most $Cq kD/T=O(k/Y)$, including both passes.

For a high class take the earliest usable representative and test all targets in later usable blocks. Drop that first block. Under its normalized law the atom bound on the first side is $C e^K/q^{r'}$. Incidence variance shows that at most $Cq^{4-r'}e^K$ second points receive fewer than $.4/q$ hits. Their retained probability at any unexposed high target is at most $C q^{4-r'-r}e^{2K}=q^{-1+o(1)}$. Even after summing over all $\le\sigma^2$ possible fresh donors this is negligible. The high-hit test now suffices.

For the integer band at $\sigma$ take the earliest usable representative, dropping its block. We only need to describe the small second domain. Its donor on the first side has point masses at most $q^{-3} e^{O(K)}$. Use fresh public proposals from the whole first space to send a row of $C q\sigma$ independent samples from this law. To see the cost, thin each proposed point by its likelihood ratio to uniform divided by an upper bound $e^{C' K}$, requiring acceptance of the entire row. The row conditional on acceptance has the desired law and a table with index length $O(qK\sigma)$ suffices with failure at most $e^{-q}$. Admit second points with fewer than one fifth of the row length divided by $q$ hits. Variance leaves at most $q e^{O(K)}$ points with underlying probability below $1/(2q)$, and the binomial tail and a union bound exclude the rest except with probability $q^{-10}$. Declare failure on oversize. This cap, with an unrestricted first endpoint subject to incidence, contains at most $q^3e^{O(K)}$ flags. Points with underlying probability below $c_0/q$ pass with probability at least $1-q^{-10}$ after increasing $C$. Use the high-hit test above on the others. The band at $3\sigma$ is handled in reverse using the latest usable representative.

### The band at $2\sigma$

We need two representatives whose laws form a sparse pair. In each pass use the charge $c_{ij}$ of (8) of the [general argument](proof.md). For **each fixed** unexposed $i$ the sum of $c_{ij}$ over $j>i$ is at most $C\sigma$. Indeed after realization the charge specifies a single rectangle at $i$, and every charged $j$ belongs to it. These probabilities are fixed at the one-pass history before choosing fresh indices.

Let $w_0=\lceil q\sigma\lambda^4/m\rceil$. Conditional on this history and the choice of $i$ in its own block, the number of later fresh $j$ with $q c_{ij}>\lambda^{-2}$ is a sum of independent indicators of total expectation at most $C q\lambda^2\sigma/m\le C w_0/\lambda^2$, since at least $m-T$ positions per block are still unexposed. The chance this count reaches $w_0$ is at most $e^{-c w_0}$. A union bound over both passes and all blocks costs $o(1/Y)$, since $w_0\gg\sqrt Y\lambda^{12}$ up to a fixed factor, and the block count is at most $C\kappa w_0$. On failure drop the class.

Take the earliest usable representative and a later usable one from the last $2w_0+1$ usable blocks with small charge to the first in both passes. If there are too few usable blocks, drop all of them. In either case the loss outside the strictly intervening blocks is $O(mw_0)=O(k/Y)$. In each pass the earlier first marginal and the later second marginal, restricted and normalized as above, have joint incidence probability under their product at most $C/(q\lambda^2)$ by the core estimate (8) of the general argument and (8) here.

Both marginal atom bounds are now $q^{-2}e^{O(K)}$. As in (9), one can choose supports of sizes $q^2 e^{-O(K)}$ on the two sides with incidence fraction $O(1/(q\lambda))$. Use independent Bernoulli inclusion with expected sizes $q^2 e^{-C K}$ for a large fixed $C$. Markov's inequality on the incidence count and concentration of both sizes suffice. Also require that every opposite point with incidence probability below $c_0/q$ has incidence fraction below $3c_0/q$ in the corresponding support. This follows by a binomial upper tail and a union bound since $q e^{-C K}\gg\sigma$.

Apply the [full sparse-pair estimate](sparse-pairs.md) once per pass at cost $O(qP\sigma)$. Its validation rows also reject a point with incidence fraction below $3c_0/q$ with probability at most $\sigma^{-100}$ for sufficiently small fixed $c_0$. In fact, the fresh validation samples are taken from subsets of relative size bounded below by a fixed constant, so the hit probability remains below $1/(20q)$, and both rows have length at least $C qY$. The two caps have product of sizes at most $q^4 e^{O(K)}$ and hence contain at most $q^3 e^{O(K)}$ incident pairs. If either actual hit probability at the target reaches $c_0/q$, use instead the corresponding high-hit test. Use all these descriptions and a constant-size mask to identify the appropriate one for each retained target.

The pointwise errors just used apply with the actual target value and both histories fixed. All new validation rows and checks are generated using fresh randomness after this conditioning. A failure may discard targets. The total expected loss for the integer and high classes is $O(k/Y)$ and their cost is $O(qP\sigma)$.
## 5. Stability of the coordinate

We explain how a slot carries a size coordinate from one step to the next. This is only an accounting device. The decoder does not have to preserve any former history.

For a reciprocal domain with coordinate $u$, allow endpoint domain bounds

```math
 e^{4\sigma-u+O(P)},\qquad e^{u+O(P)}.
 \tag{12}
```

The open-class tree gives this form at surviving targets with $u=b_i$ of their block. For the integer sparse tests the analogous coordinate is the corresponding integer multiple of $\sigma$. In all integer and high classes we also allow a special type with no more than one partner per second point, or its reverse. Here are details ensuring these are the only forms needed.

In the [high-hit test](high-hit.md) additionally declare failure if more than $C q e^Y$ lines have the required number of sampled rectangle memberships. The expectation bound there gives extra failure $O(e^{-Y})$. Among accepted pairs, the frequently occurring second points have $O(q)$ possible values, giving (12) at $u=\sigma$. For all other second points with multiple accepted partners the proof there puts each pair in one of those $O(qe^Y)$ rectangles of lines, with $O(q)$ endpoint values on each side per line. These have (12) at $u=2\sigma$. The others have at most one first partner per second point. Use a constant-size type mask, with the roles interchanged for a reversed test. The special types and integer values will be treated together as boundary states.

Suppose a slot survives two consecutive steps. Let $P_-$ denote the preceding $P$, and let $u_v$ be its current marking coordinate in a reciprocal class. The retained flag law at its assigned pass has mass at least $.8$ before normalization, individual atoms at most $e^K q^{-3}$, and is supported inside both the former domain and the current marking domain. This is because the former context is part of $\theta_0$.

* If the old domain has (12) at $u_-$ and the current marking is reciprocal, intersect the two endpoint domains. The product of sizes is at most $q^4\exp(CP_- - |u_--u_v|)$. By mixing it cannot contain $.8 q^3e^{-K}$ flags unless $|u_--u_v|\le C'(P_-+K)$.
* If the old domain was special with at most one partner per second point and the current marking is reciprocal, then $B_v\ge .8 q^3 e^{-K}$. Thus $u_v$ is within $O(K)$ of $3\sigma$. The reversed type gives the other extreme.
* If the current marking is high, it bounds the number of partners on at least one side by two. The same counting in the former domain (12) forces its coordinate within $O(P_-+K)$ of an extreme. Old special types are already boundary states.

For clarity, identify all three integer sizes to a single point in the two closed intervals $[\sigma,2\sigma]$ and $[2\sigma,3\sigma]$, with distance given by shortest paths along them. Put every boundary state at that point. By (11), the integer-band widths and the three comparisons, the old state and the label of the new surviving slot differ by at most $C(P_-+K)$ in this distance. More generally, at the **current step before tree deletions**, every candidate open block has label $b_i$ and every other class the boundary label. The same comparison already holds for a prospective target with retained probability at least $.8$ and satisfying the block conditions in Section 3. Its new label, if it survives, is that prospective label. The comparisons do not depend on a later test succeeding.

For a step beginning with $D$, at most $O(\lambda^2 K)$ total future movement is possible for a surviving label. Indeed up to the last performed step the preceding values of $D$ decrease at least geometrically with ratio $2/\lambda$ as long as the next step is still performed, by the schedule. The first term of the movement estimate also allows $P_-\le\lambda^2K$. This bound applies between the present prospective label and any future one for the same surviving slot. Thus in intervals well inside a single open band and much wider than this movement, a future slot has to have come from a slightly enlarged interval in the same band.

## 6. Completing the bound

Apply [the tree estimate](pivot-tree.md) to each open class. It uses (7)–(11) and the stability just proved. The two tests per split, one in each pass, use the same representatives. They furnish (12) inside incident pairs and hence log domain size at most $3\sigma+CP$ by mixing. Including failures, boundary blocks and trimming, the expected loss is $O(k/Y)$ in each step apart from a total over all steps of $O(k/\lambda^2)$ at sparse scales. The expected total open-class description length **in one step** is $O(kD/\lambda^3)$, including its tree information. The other classes cost $O(qP\sigma)=O(kD/\lambda^3)$.

Send length and constant-alphabet masks specifying classes, target blocks, passes, test types and survivors. The ordered list before this step has at most $k$ positions. Its slots can be indexed afresh by the masks. No original stream indices are required. Test indices use bounds on lengths or self-delimiting codes. All parameters such as integer sizes, block indices, the finite tree, precision for domain sizes and table lengths can be communicated in $\sigma^{O(1)}$ additional bits, since there are $\sigma^{O(1)}$ blocks and nodes and every length is at most $q\sigma^{O(1)}$. The rule for the tree uses label comparisons internally. Only the chosen splits, target assignments and tests must be decoded.

One can condition on all public proposal tables, independent of the stream and of each step's input law, when using the resulting expected lengths. Equivalently fix fresh tables in each step by averaging the sum of the nonsparse losses divided by $k/Y$ and lengths divided by their respective bounds. The cumulative sparse-deletion estimate is deterministic even for the resulting choices. For private random choices no seeds need be sent when the output is a mask or a transmitted row. The entropy bound for a prefix code gives (4). The input lower bound (2) continues to apply to the entire distribution of the resulting subsequence.

We may now carry out the schedule of Section 1. With $`D\le2C_*`$ the upper estimate (5) contradicts (2), since the expected length is at least $k/2$ and $\log\kappa\to\infty$. Thus a stream exists with independence number less than $k$. The diagonal argument at the end of the [general proof](proof.md) applies with power twelve on $\lambda$ and $Y^{3/2}$ in place of $Y^2$. Explicitly, if the minimum independence number divided by $q\sigma Y^{3/2}$ is unbounded along primes, pass to a subsequence with that quotient $L(q)\to\infty$ and use $\lambda=\min(\log Y,L(q)^{1/24})$. We would have $L(q)\le\sqrt{L(q)}$. Taking a prime between $x$ and $2x$ with $`x=c' t/(\log t\,(\log\log t)^{3/2})`$ and $c'$ small yields (1).

The argument is a written partial result contingent on the cited geometric and entropy inputs. The [review notes](scale-review.md) describe the checks and limitations. There is no independent mathematical review or Lean verification.
