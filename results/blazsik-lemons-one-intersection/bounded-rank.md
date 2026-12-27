# The even one-intersection conjecture when the rank grows slowly

**Theorem.** For every sufficiently large even integer $k$, let $r\ge 2$ be an integer satisfying $`r^{200r}\le k`$. If a finite hypergraph of edge sizes from $2$ to $r$ is the union of $k$ types, each with no two edges meeting in exactly one point, then it has a weak proper vertex $k$-coloring.

In particular [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5) holds for every fixed rank bound and all sufficiently large even $k$ depending on that bound. The type decomposition is obtained by coloring the one-intersection graph. The theorem permits all $k$ types to lack matching support or circuit elimination. It leaves open the case of unrestricted rank relative to $k$, including a fixed $k\ge 6$ with arbitrarily large edges. See [issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842).

The argument first forces large dense regions of the pair graph to be cliques by moving the hole in a partial coloring. We color those cliques by random injections. A vertex with many neighbors in them saves colors through repetitions. We postpone those vertices. Among the others we arrange repetitions using a random partial coloring. The final two stages use counting to handle edges larger than pairs. A key point throughout is that even a few uncolored points may support very many edges with almost completely colored tails. We reduce high codegrees and prohibit small certificates of such concentrations.

## 1. The reduced instance

Assume a counterexample and take the one from [the structural reduction](dense-blocks.md). Throughout, estimates are uniform in the order of the hypergraph. The parameter tending to infinity is $k$. Use the absolute constants

```math
\tau=10^{-3},\qquad \delta=10^{-14},\qquad
\epsilon=\delta/10000,\qquad a=\tau^3/100.
```

Write $G$ for the original graph of pairs. Its maximum degree is at most $k$. The total number of larger edges through any vertex is at most $`k(r-1)^{r-1}\le k^{1.005}`$ by the reduction. Also $r\le k^{0.005}$.

Call the maximal cliques of $G$ of size at least $(1-\delta)k$ the *blocks*. They are disjoint, have size at most $k$ and every outside vertex has at most one neighbor per block. These facts hold for large $k$ since $(1-\delta)k>r+1$ and any two blocks have combined size at least $2(1-\delta)k>k+2$. Write $D$ for their union. There is one other consequence we will use.

> A subset of vertices outside $D$ of size between $(1-\delta/2)k$ and $k$ contains at least $\epsilon k^2$ missing pairs of $G$.

Otherwise discard vertices missing at least $k/20$ neighbors within the set. Fewer than $40\epsilon k$ are discarded. The remainder has size at least $(1-\delta)k$ and minimum internal degree at least nine tenths of its size. By the reduction it lies in a block, a contradiction.

For each pair of vertices lying together in at least $\sqrt{k}$ original larger edges, add an auxiliary pair. Discard every larger edge containing an added pair. Coloring this strengthened instance suffices. Write $P$ for all pairs, with the original ones included, and $\mathcal E$ for the remaining larger edges. We have

```math
\Delta(P\setminus G)\le k^{0.51},\qquad
\Delta(\mathcal E)\le k^{1.005},\qquad
\Delta_2(\mathcal E)\le\sqrt{k}.
```

Here the last quantity counts edges through a pair. The first estimate follows by summing larger-edge codegrees through a vertex. No larger edge in the original reduced instance contains an original pair.

For $v$ outside $D$ put $Z_v=N_G(v)\cap D$, $m_v=|Z_v|$. Partition these outside vertices into $H$ with $m_v\ge\tau k$ and $L$ with $m_v\lt\tau k$. Membership uses only original pairs.

## 2. Controlling monochromatic tails

For an uncolored vertex $z$, a *tail* is $`e\setminus\{z\}`$ for $`z\in e\in\mathcal E`$. We count a tail when it is completely colored and monochromatic. During each stage fewer than

```math
b=\lceil k^{1/4}\rceil r\sqrt{k}=o(k)
```

new tails will be counted at each vertex still waiting after that stage. The following observation explains the scale. Put $s=\lceil k^{1/4}\rceil$. For tails newly counted, consider their nonempty sets of positions in the current stage. If there are at least $b$ tails, one can select $s$ with pairwise disjoint such sets. Each chosen tail excludes at most $r\sqrt{k}$ tails, including itself, by the codegree bound.

In estimates below a certificate using $s$ tails at a specified vertex has at most $`\binom{\lceil k^{1.005}\rceil}{s}`$ choices. In particular, for any fixed $C>0$,

```math
\binom{\lceil k^{1.005}\rceil}{s}(C/k)^s
\le (2eC k^{0.005}/s)^s
=\exp(-\Omega(s\log k)).
```

We use this bound both in random partial coloring and in the counting argument. In a partial stage one can designate all positions eligible to receive color for that stage. A tail counted by its end must have all its designated positions colored.

## 3. Coloring the blocks

Pad each block to $k$ positions with dummy points. Assign the colors $1,\ldots,k$ by independent uniform random permutations, one per block. We claim there is a choice satisfying all the following.

* It is proper on $D$ for $P$ and $\mathcal E$, and fewer than $b$ tails are counted at every outside vertex.
* Each $v\in H$ has at least $ak$ repeats on $Z_v$, where repeats mean the number of positions minus the number of distinct colors.
* If $v,w\in L$ are adjacent in $G$, $m_v\ge\delta k/4$ and $|Z_v\cap Z_w|\le m_v/4$, at least $m_v/4$ positions in $Z_v$ have colors absent on $Z_w$.

### Local lemma convention

An atomic event prescribes distinct images on specified positions within each of some blocks. Its resources are its positions and its block-color pairs. Join events sharing any resource. We use the permutation form of the lopsided local lemma, in the spirit of [Lu and Székely](https://people.math.sc.edu/lu/papers/randinj.pdf). Here are details for this application.

Conditioning on an atom can be implemented by successively swapping the required color into each specified position. At each step the distribution stays uniform subject to the prescriptions made so far, by equal preimage counts. Any nonneighbor atom already true stays true, because its positions and colors in those blocks are disjoint from the prescriptions. Thus the probability of an atom given avoidance of any set of nonneighbors cannot exceed its original probability.

It therefore suffices to assign numbers $0\le x_A\lt 1$ with

```math
\Pr(A)\le x_A\prod_{B\sim A}(1-x_B).
```

Indeed by induction on the number of events avoided, the conditional probability of $A$ given avoidance is at most $x_A$. First condition on avoiding the nonneighbors, then divide by the probability of also avoiding the neighbors. The latter is at least the product of their $1-x_B$ by the induction hypothesis applied one at a time. This also gives positive probability of simultaneous avoidance. The same argument works for ordinary independent trials with events joined when they share a trial.

### Atoms and their weights

Use atoms with $h$ prescribed positions and weights

```math
x_A=\Pr(A)\exp(20\delta h).
```

We verify that the sum of weights using any one resource is at most $2\delta$, and that each weight is at most $1/2$ for large $k$. An atom uses $2h$ resources, so the product in the local lemma is at least $\exp(-8\delta h)$, as needed.

For each edge inside $D$ crossing blocks, forbid each assignment putting it all in one color. Only edges with one point per occupied block matter. A pair atom has probability $1/k^2$. Each position is on at most $\delta k+1+k^{0.51}$ pairs leaving its block, by the clique size and the auxiliary degree. Thus the pair weight at any position is at most $`(\delta+o(1))\exp(40\delta)`$. The same bound holds for a block-color pair by summing over the at most $k$ positions of the block with this one color. Larger edges contribute $o(1)$ to either sum since for size $j\ge3$ the weight per prescribed color is $`(\exp(20\delta)/k)^j`$ and the degree is at most $k^{1.005}$.

For each outside vertex and each choice of $s$ disjoint tails inside $D$, pick two fixed positions per tail. Forbid all assignments to these $2s$ positions giving equality within each chosen pair. Exposing pair by pair, the probability is at most $`(2/k)^s`$ since fewer than $k/2$ positions of each block have been exposed. Thus the total weight for a specified vertex is $\exp(-\Omega(s\log k))$ by Section 2, including the factor $\exp(40\delta s)$. These events suffice for the tail bound.

For $v\in H$ use its first $M=\lfloor\tau k\rfloor$ positions in $Z_v$ in any fixed order. Their colors are independent and uniform since the positions are in distinct blocks. Forbid every assignment with fewer than $ak$ repeats. With $j=\lceil ak\rceil$, the probability of such an assignment in aggregate is at most

```math
\binom Mj \prod_{i=0}^{M-j-1}(1-i/k)
\le (eM/j)^j\exp(-(M-j)(M-j-1)/(2k))
\le\exp(-\tau^2 k/5).
```

Indeed deleting $j$ positions would leave distinct colors. The last estimate uses $`a\log(e\tau/a)\lt \tau^2/100`$. The total weight for this vertex is exponentially small even with the factor $\exp(20\delta M)$.

For each ordered pair $v,w$ in the last requirement, forbid the failing assignments on $Z_v\cup Z_w$. Expose $Z_w$ first. In $Z_v\setminus Z_w$, the remaining colors are independent across positions with at most one color excluded per block. Failure requires at least $m_v/2$ of these positions to use colors appearing on $Z_w$. Its probability is at most $`2^{m_v}(2\tau)^{m_v/2}\le\exp(-2m_v)`$. The weight factor is at most $`\exp(40\delta\tau k)\le\exp(m_v)`$, giving exponential decay.

For clarity, the last three bounds sum over all atoms for one vertex or one ordered pair. Only polynomially many such groups can involve a given resource. A position is in edges through at most $`k+r k^{1.005}`$ other vertices in the original graph and larger edges, and the ordered-pair requirements use at most one additional graph step. For an image resource multiply this bound by at most $k$ positions in the block. Consequently their contributions per resource are $o(1)$, uniformly even for arbitrarily many vertices. Together these estimates prove the claimed weight bounds and the block coloring claim.

## 4. A partial coloring outside the blocks

Keep the assignment on $D$. Independently at each vertex of $L$ try a uniform random color from the whole palette. Erase the attempted colors at **all** vertices of $L$ on monochromatic edges in $D\cup L$ of $P$ or $\mathcal E$. Do not erase any block colors. This leaves a proper partial coloring. We will arrange that fewer than $b$ new tails are counted at every vertex still uncolored, and that there is a constant $\sigma>0$ such that each uncolored $v\in L$ satisfies

```math
|\{\text{colors on colored }P\text{-neighbors of }v\}|
+|\{\text{uncolored }P\text{-neighbors of }v\text{ in }L\}|
\le (1-\sigma)k.
```

The vertices of $H$ are deliberately left out of this inequality. After $L$ is completed they will have their own savings from the block stage.

### Opportunities to save a color

For $v\in L$ write $T_v=N_G(v)\cap L$. If $m_v+|T_v|\le (1-\epsilon)k$ or $Z_v$ already has at least $\epsilon k$ repeats, the inequality follows with $\sigma=\epsilon/2$ for large $k$, even counting all auxiliary pairs. Consider the other vertices. We describe a family of witnesses for each, using just **one** of the two cases below at each vertex. For a specified color $c$, a witness is a set of one or two vertices of $T_v$, all trying $c$ and none forbidden $c$ by a $P$-neighbor in $D$.

**Small $m_v$.** If $m_v\lt\delta k/4$, then $|T_v|\ge (1-\delta/2)k$. By Section 1 at least $\epsilon k^2/2$ unordered pairs inside $T_v$ are nonedges even of $P$, for large $k$. Use these as two-point witnesses. Each has at least $k/2$ permitted common colors from the block restrictions since both vertices are in $L$ and auxiliary degrees are $o(k)$.

**Larger $m_v$.** If $m_v\ge\delta k/4$, use one-point witnesses $w\in T_v$ with $|Z_v\cap Z_w|\le m_v/4$, requiring their tried color to occur on $Z_v$. At most $4(\delta k+1)$ vertices of $T_v$ fail the overlap bound, by summing incidences of $Z_v$ outside their blocks. There are at least $k/2$ choices of $w$. For each such choice Section 3 supplies at least $m_v/4$ positions colored outside the palette on $Z_w$. Subtract fewer than $\epsilon k$ repeats at $v$ and at most $k^{0.51}$ auxiliary exclusions at $w$. This leaves at least $\delta k/20$ distinct permitted colors.

Let $X_v$ count colors with a witness. Let $Y_v$ count colors having a witness with some member erased because of a monochromatic edge of that color. Each color counted in $X_v-Y_v$ saves at least one in the inequality, by repetition within $T_v$ or between $T_v$ and $Z_v$.

There exists a fixed $\beta>0$ such that $\mathbb E(X_v-Y_v)\ge\beta k$ in both cases. First consider erasures from pairs only. For each permitted witness and color, require the indicated $q$ vertices to try that color and forbid it at every other vertex of $T_v$ and at the other low vertices adjacent in $P$ to the witness. This has probability at least $`k^{-q}(1-1/k)^{4k}`$. For a fixed color these events for different witnesses are disjoint, since the set trying it in $T_v$ is specified exactly. There is no other witness of that color to be spoiled, and these vertices survive all pair conflicts. The counts above give a linear lower bound in expectation.

The expected number of colors lost through larger edges is $o(k)$. At any one point of $T_v$, at most $b$ such edges have only that one point in $L$ and a monochromatic tail in $D$. Each causes an erasure with probability $1/k$. Every other relevant larger edge is monochromatic with probability at most $1/k^2$, since it has at least two attempted positions with a prescribed color or at least three with no prescription. Summing over $T_v$ gives at most $`k(b/k+k^{1.005}/k^2)=o(k)`$.

### Concentration and simultaneous choice

Here is a short version of the [self-bounding function argument of Boucheron, Lugosi and Massart](https://doi.org/10.1214/EJP.v14-690) for these counts. For $F=X_v$ or $Y_v$, each color counted has a certificate involving at most $r+2$ trials, consisting of a witness and, for $Y_v$, a conflicting edge. Every specified trial has that one color. Let $F_i$ be the minimum of $F$ over values of trial $i$ with the others fixed. Then

```math
0\le F-F_i\le 1,\qquad
\sum_i(F-F_i)^2\le (r+2)k.
```

Indeed only the old color can be lost on a change, and a trial outside one chosen certificate per counted color cannot cause any loss.

For completeness write $`\mathop{\mathrm{Ent}}(Z)=\mathbb E(Z\log Z)-\mathbb E Z\log\mathbb E Z`$ for positive $Z$. On a product space this is at most the sum of the expected single-coordinate entropies. This follows by iterating the identity decomposing entropy into expected conditional entropy plus the entropy of the conditional mean, and using convexity of entropy as a functional of $Z$ (the log-sum inequality). For $Z=e^{\lambda F}$ with $|\lambda|\le1$, bound each conditional entropy by

```math
\mathbb E_i[ Z\log(Z/u)-Z+u],
\qquad u=e^{\lambda F_i},
```

since the right side is minimized at $u=\mathbb E_i Z$. Using $`e^{-y}-1+y\le 2y^2`$ for $|y|\le1$ gives

```math
\mathop{\mathrm{Ent}}(Z)\le 2\lambda^2(r+2)k\,\mathbb E Z.
```

Equivalently the derivative of $`\lambda^{-1}\log\mathbb E e^{\lambda F}`$ is at most $2(r+2)k$. Integrating between zero and $\lambda$ in either direction yields $`\log\mathbb E e^{\lambda(F-\mathbb EF)}\le 2\lambda^2(r+2)k`$. Thus deviations of size $\beta k/4$ have probability $\exp(-\Omega(k/(r+2)))$ by the exponential Markov bound, taking $|\lambda|$ a sufficiently small constant multiple of $1/(r+2)$. We may take $0<\beta\le 1$.

For each vertex (including those of $H$), also exclude having $s$ newly monochromatic tails with nonempty disjoint attempted parts, even before erasures. During this test the vertex itself is ignored. Only tails lying in $D\cup L$ with a point in $L$ matter. Each has probability at most $1/k$ of being monochromatic since it has size at least two. The disjoint parts give independence, so Section 2 bounds the failure probability by $\exp(-\Omega(s\log k))$.

All these bad events are local. In the graph joining points on a common edge of $P$ or $\mathcal E$, degrees are polynomial in $k$ and only trials within distance two of the specified vertex are used. Each event therefore shares trials with polynomially many others. Their probabilities decay faster than any inverse polynomial, so the ordinary local lemma gives simultaneous success (use weights twice a common upper bound). We obtain the asserted inequality with $`\sigma=\min(\epsilon/2,\beta/4)`$ for large $k$, absorbing the auxiliary degree. Section 2 gives the required bound on new tails.

## 5. Completing one group at a time

We finish by a counting argument of the type used by [Rosenfeld and by Wanless and Wood](https://arxiv.org/abs/2008.00775). The counts will include an extra constraint protecting the vertices in the last group.

First let $U$ be the still uncolored part of $L$. Call the already colored vertices fixed. Each $v\in U$ has the sum of its number of distinct fixed pair-neighbor colors and its pair degree in $U$ at most $(1-\sigma)k$. Later we take $U=H$, with everything else fixed. For the second application the analogous bound holds with $a/2$ in place of $\sigma$ by Section 3, because all the $ak$ repeats at the original block neighbors persist and the auxiliary degree is $o(k)$. In either application put $`c=\min(\sigma,a/2)/4>0`$.

At each application, fewer than $3b$ tails at any $v\in U$ are already counted. This is true in the first application by Sections 3 and 4. To ensure it for the second application, impose the following extra prohibitions during the first one.

* For each $z\in H$, choose any $s$ tails through $z$ contained in the fixed positions together with $U$, with nonempty, pairwise disjoint parts in $U$.
* Forbid making all those tails monochromatic, with the color free to differ between tails.

Use every such choice. No extra prohibitions are needed in the second application.

For any $W\subseteq U$, let $N(W)$ count assignments on $W$ proper together with the fixed positions and respecting every extra prohibition fully present there. We claim for all $x\in W$ that

```math
N(W)\ge ck N(W\setminus\{x\}).
```

This implies existence by starting with the empty set. Proceed by induction on $|W|$. From each assignment without $x$, at least $4ck$ choices obey the pair constraints. Fewer than $3b=o(k)$ more are excluded by larger edges with all other positions fixed.

For any remaining larger edge fully present and through $x$, let $q\ge 2$ be its number of positions in $W$. There are at most $k$ bad patterns on those $q$ positions if none is fixed in the edge, in which case $q\ge 3$. Otherwise there is at most one. Delete all $q$ positions, then bound the count on the smaller set by the induction hypothesis, comparing with $`N(W\setminus\{x\})`$. The fraction in units of this last count is at most

```math
\frac{k}{(ck)^{q-1}}\quad(q\ge3,\ \text{no fixed point}),\qquad
\frac{1}{(ck)^{q-1}}\quad(q\ge2,\ \text{some fixed point}).
```

Thus the total cost is $`O_c(k^{1.005}/k)=o(k)`$.

An extra prohibition with $x$ among its positions has $s$ disjoint nonempty groups of variable positions. For a group of size $j$ write $p_j$ for the number of patterns making its tail monochromatic. We have $p_1\le 1$ because tails have at least two vertices, and $p_j\le k$ otherwise. Hence $`p_j/(ck)^j\le C_c/k`$ with a fixed $C_c$ for large $k$. Deleting all groups and using the same induction bounds the cost in the same units by

```math
ck\prod_{\text{groups}}\frac{p_j}{(ck)^j}
\le ck(C_c/k)^s .
```

There are at most $`r k^{1.005}`$ possible roots $z$ for prohibitions using $x$. Summing over choices at each root costs $o(1)$ by Section 2. All losses fit within the available margin for large $k$, proving the claimed inequality.

With the first group colored, the extra prohibitions and Section 2 ensure fewer than $b$ newly counted tails at each vertex of $H$. The second application is now valid and completes the coloring. This contradicts the reduced counterexample, proving the theorem.

## Scope and checks

The only parity input is the obstruction to covering a clique of order $k+1$ by $k$ matchings in the [structural reduction](dense-blocks.md). No bound on the number of blocks or on the number of vertices enters the estimates. The constants leave considerable slack and give no useful numerical threshold for small $k$. This is a partial written result with author checks, without independent review or Lean verification.
