# A direct sparsity reduction for the four-clique case

This note gives a reduction for [issue 1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531). It uses the ordered flags of Bradač and the simultaneous rectangle occupancy and selection idea described with [sources](sources.md) in [Section 1 of the main argument](proof.md). The simultaneous bound needs no assumptions on conditional laws. The row consists of actual flags of the tuple. The [separate law-based estimate](high-hit.md) also works with a small positive conflict rate. The reduction here needs exact consistency.

## A simultaneous bound

Take $q$ a sufficiently large prime power and $\sigma=\log q$. Sample $N=\lfloor q^3\sigma\rfloor$ independent uniform incident flags in $\mathrm{PG}(3,q)$. With probability tending to one the following holds simultaneously for every consistent subsequence $F=((a_i,b_i))_{i=1}^k$ and every real $L\ge B_0 \sigma$. Put

```math
 u_j=\#\{i\lt j:a_i\perp b_j\},\qquad
 v_i=\#\{j>i:a_i\perp b_j\},\qquad
 m=\#\{i:\max(u_i,v_i)\ge L\}.
```

For absolute constants $B_0,C$ one has

```math
 m\log\left(1+\frac{m}{q\sigma}\right)
 \ \le\ C\left(q\sigma+\frac{k\sigma}{L}\right).
 \tag{1}
```

In particular for a fixed $0<\delta<1$ and $k\ge (B_0/\delta)q\sigma$, at most $O_\delta(q\sigma)$ positions have $\max(u_i,v_i)\ge\delta k/q$. With the smaller threshold $L=B_0\sigma$ and $k/(q\sigma)\to\infty$ the number of exceptional positions is $o(k)$. Both directions are counted in the order of the same tuple.

### Two simultaneous stream properties

Write $Q_j=1+q+\cdots+q^j$ and $M=Q_3 Q_2$. As in the main proof, with probability $1-o(1)$ every annihilator rectangle occurs at most $B\sigma$ times for an absolute constant $B$. This uses the binomial tail with a sufficiently large fixed constant, since the mean is $O(\sigma)$ and there are only polynomially many rectangles.

The second property is a direct counting bound. For integers $n,h\ge1$ consider a scheme in which one sends

* an orientation and a row of $h$ arbitrary flags in order,
* $n$ second points in order, and a specification of the interleaving with the row.

If the decoder produces at most one ordered $n$-tuple from each message, for this fixed decoding rule the probability that any such output is an actual subsequence of the stream is at most

```math
 2 M^h Q_3^n \binom{n+h}{h}\binom{N}{n}M^{-n}
 \ \le\ \exp\left(C_1 h\sigma-n\log\frac{n}{C_2 q\sigma}\right)
 \tag{2}
```

for absolute $C_1,C_2$. Indeed $NQ_3/M\le q\sigma$ and $\binom{n+h}{h}\le2^{n+h}$. This union bound does not require that the row be genuine. Repeated points or flags incur no extra cost. Decoding in the reversed, swapped system is followed by conversion to the original order. The interleaving specifies only how many sampled entries precede each decoded flag. If a slot occurs in both lists, place its decoded copy before its row copy to implement strict precedence.

For the rule below, take a union bound over $1\le n,h\le N$. With probability $1-o(1)$ every recoverable subsequence satisfies

```math
 n\log\frac{n}{C_2 q\sigma}\le C_1 h\sigma+12\sigma .
 \tag{3}
```

Indeed the sum of the bounds for violating pairs is at most $N^2 e^{-12\sigma}$. Work on the intersection of the two stream properties.

### The decoder and a row witnessing success

The rule for a received second point $y$ is to span $y$ and all row second points $b$ at earlier row positions with $a\perp y$. If the vector dimension is three there is a unique annihilating first point. Output it with $y$. Otherwise declare failure. All steps are deterministic, so (3) applies.

Consider a position with $u_j\ge L$, and put $(x,y)=(a_j,b_j)$. Consistency places all the second points of these hits in the projective plane $x^\perp$. **At most $2B\sigma$ of the hits lie on any projective line through $y$.** In fact, those with $b=y$ are in the rectangle of the point $y$. For another $b$ on the line, the corresponding $a$ annihilates $b$ and $y$, hence the whole line, and the flag belongs to the rectangle of that line.

Take $B_0\ge8B$. If $m>0$ then $L\le k$, and we draw $h=2\lceil 8k/L\rceil$ independent uniform indices with replacement from the tuple. For large $q$ we have $h\le N$. Sort the row by index after drawing. For any fixed such position, the first half of the draws before sorting contains a hit with $b\ne y$ except with probability at most $\exp(-6)$. Given a first hit of this kind, the second half contains a hit off the line it determines with $y$ except with probability at most $\exp(-6)$. These three points span $x^\perp$, since all earlier hits lie there. Thus the row recovers this position with probability at least $1-2e^{-6}$.

Either the forward or the reversed, swapped scan has at least $m/2$ such positions. Fix that orientation. Averaging supplies a single row recovering $n\ge m/4$ of them. Send only those $n$ second points and their interleaving with that row. In particular, the bound contains no $\binom{k}{n}$ term.

For $m\le C_3 q\sigma$ inequality (1) follows by increasing the constant. Otherwise take $C_3$ large enough that $n\ge m/4$ implies

```math
 n\log\frac{n}{C_2q\sigma}\ge
 \frac{m}{8}\log\left(1+\frac{m}{q\sigma}\right).
```

Apply (3) and $h=O(k/L)$ to obtain (1).

## Consequence and remaining task

On such a stream, every consistent subsequence with $k/(q\sigma)\to\infty$ contains one of size $(1-o(1))k$ in which **each** point has at most $B_0\sigma$ future hits, and **each** second point has at most $B_0\sigma$ earlier hits. Just delete the exceptional positions, since deleting positions cannot increase either count. Thus for the sharp order at $s=4$ it would suffice to prove a uniform $O(q\log q)$ length bound on these sparse consistent subsequences in a stream also enjoying the two properties above. The sparsity reduction on its own supplies no such bound.

The dimension is important. In higher projective dimension the two linearly independent directions obtained in the row need not determine the entire annihilating hyperplane. This proof makes no assertion for those dimensions.

## Removing full-rank positions while tracking entropy

Here is a complementary reduction for the same dimension. It is deterministic, and does not require the stream properties above. For a consistent tuple of length $k$, at each $(x,y)$ form the vector span of $y$ and all earlier second points $b$ at positions with $a\perp y$. It lies in $x^\perp$ by consistency. Delete every slot where this span has dimension three, testing against the **original** prefix. Reverse the remaining tuple, swap systems and repeat, then restore the original orientation. Denote the final subsequence by $G$, of length $n$.

A three-symbol mask records whether each original slot survives, is removed in the first scan, or is removed in the second. For each deleted slot send just its second point in the orientation of that scan. To undo the second scan, read its input in scan order. At each deleted position the earlier reconstructed flags and the transmitted point determine a unique annihilator, the missing partner. Undo the first scan in exactly this manner on the result. Consequently for **any** law of a consistent tuple $F$ of fixed length $k$,

```math
 H(G)-3\sigma\,\mathbb E n
 \ \ge\ H(F)-3\sigma k-O(k).
 \tag{4}
```

Indeed the mask takes at most $k\log 3$ nats and the deleted endpoints at most $(k-\mathbb E n)\log Q_3$ in conditional entropy. A selected tuple from [the stream entropy bound](proof.md) therefore leaves a surplus of at least $k\log(k/(q\sigma))-O(k)$ on the right. This reasoning controls surplus, not a fixed fraction of positions. For instance it only implies $\mathbb E n\gg k\log(k/(q\sigma))/\sigma$ directly when $k/(q\sigma)\to\infty$, by $H(G)\le\log(k+1)+\mathbb E n\log M$.

The two span bounds of dimension **at most two** on $G$ are hereditary under taking further subsequences. In particular a marking scan using spans of just the earlier expensive second endpoints has rank at most two at the current flag, in either orientation. Thus the high classes with rank sum greater than four from Section 2 of [the main argument](proof.md) cannot occur after this reduction.

## Using the first exposed hit

We give a quantitative consequence of the hereditary rank condition. Unlike the core estimate, it needs no regularity of the target law. In particular the target could be known exactly. We stay in the original orientation for the proof.

Let a random tuple with both span bounds have at most $k$ slots. Allow an initial history specifying its length. In each of $T$ rounds the history records the flags revealed so far. A fresh set of indices $E$ is chosen independently of the still hidden flags given this history, then the flags there are revealed. For simplicity write $F_i$ for the flag of this tuple at position $i$. Let $S$ be any history-determined set of targets for the round, which may include previously revealed positions. For each $i\in S$ use the vector of fresh flags other than $i$ itself, with conditional mutual information

```math
 I_i=I(F_i; F_{E\setminus\{i\}}\mid\text{fixed history and indices}).
```

We write this as an information at the given history, before seeing any values in the fresh set. For a possible second endpoint $y$ at $i$, look among previously exposed positions strictly earlier than $i$ for any $(a,b)$ with $a\perp y$ and $b\ne y$. If one exists, fix the line $L_i(y)$ through $y$ and that $b$. For a realized target all such choices give the same line by the span bound. On zero-probability cases use any fixed tie-breaking rule.

Define an event $V_i$ involving the target and the fresh vector. If the line is already defined, it is the event that some earlier fresh hit has second point off that line. If the line is undefined, it is the event that some earlier fresh hit has second point different from $y$. In the actual law the former event is impossible and the latter can occur at most once per position through all rounds, since it defines the line thereafter. With $P$ the actual law and $Q_i$ the product of the target marginal and the joint fresh-vector marginal at that history, event transfer from Section 1 of [the main argument](proof.md) gives

```math
 \sum_{\text{rounds}}\mathbb E\sum_{i\in S} Q_i(V_i)
 \ \le\ \frac{1}{1-e^{-1}}
 \left(k+\sum_{\text{rounds}}\mathbb E\sum_{i\in S} I_i\right).
 \tag{5}
```

This also works with target sets varying by round, since the count of first hits uses every reveal, even in rounds when the position is not targeted.

### Open bands

For each fresh index $j$ let $\nu_j$ be any submeasure of its conditional flag marginal dominated pointwise by that marginal. Assume the measures of interest have marginal atoms bounded by

```math
 \max_a \nu_j^A(a)\le C e^{6K+w_j-4\sigma},\qquad
 \max_b \nu_j^B(b)\le C e^{6K-w_j}
 \tag{6}
```

with $K>0$. Here $w_j$ is the logarithm of a marginal size parameter. Consider donors $j$ with $\sigma+10K<w_j<3\sigma-10K$ and $|w_j-2\sigma|>10K$. At a given $y$ the mass with $b=y$ is at most $C e^{-4K}/q$. For any line $L$ the mass of its rectangle is at most

```math
 (q+1)\min\left(\max_a\nu_j^A(a),\max_b\nu_j^B(b)\right)
 \le C' e^{-4K}/q.
```

An earlier hit with $b\ne y$ that respects the defined line has its flag in precisely that line's rectangle. With no line yet defined, every earlier hit with $b\ne y$ triggers $V_i$. Thus for each $i$,

```math
 \mathbb E_{y\sim p_i^B}
   \max_{j\in E,\ j\lt i\ {\rm as\ above}}\nu_j^A(y^\perp)
 \ \le\ Q_i(V_i)+C'' e^{-4K}/q ,
 \tag{7}
```

where $p_i^B$ is the actual second marginal at this history and an empty maximum is zero. To see why there is no factor $|E|$, fix $y$ and take a maximizing index before drawing the fresh vector under $Q_i$. Its exceptional hit probability is bounded by that of the union defining $V_i$.

For example if the information sum in (5) is at most $CkD$ for $D\ge1$, some deterministic round has expected sum of the maxima over all targets at most $C' kD/T+C''k e^{-4K}/q$. With both orientations present one may select the same round by bounding the sum of their nonnegative errors. This is a version of the vector estimate in Section 4 of [the main argument](proof.md) without a target endpoint cutoff.

### Integer bands

Suppose also that each joint atom of $\nu_j$ is at most $q^{-11/4}$. For any $1\le\lambda\le q^{1/4}$, mark the second points with marginal mass at least $1/(q\lambda)$ and the lines whose rectangle has at least that mass. There are at most $q\lambda$ such points and at most $2q\lambda$ such lines by [the second-moment bound for line rectangles](high-hit.md), which also holds for subprobabilities by padding with a null outcome. For each donor, outside the union of the listed points and listed lines the error term on the right of (7) may be replaced by $2/(q\lambda)$. More precisely, take the maximum for each $y$ only over donors whose own exceptional set omits $y$. The same proof applies.

When $K=o(\sigma)$, $\log\lambda=o(\sigma)$ and (6) holds with $|w_j-r\sigma|\le10K$ for $`r\in\{1,2,3\}`$, this exceptional set has size $O(q^r\lambda)$. For $r=1$ the first marginal cap times $q+1$ is $q^{-2+o(1)}$, so no line is listed. For $r=2$ count the $q+1$ points per listed line. For $r=3$ the second marginal cap excludes both types. The lists cost $O(q\lambda\sigma)$ bits per donor. The reversed statement uses the swapped marginal parameters.

The estimates (4)–(7) isolate two separate issues. A new encoding must still control how many slots are available after eliminating full spans, and how much it costs to specify the successive sparse domains and any exceptional lists. These estimates do not yet supply the constant-factor Ramsey bound.
