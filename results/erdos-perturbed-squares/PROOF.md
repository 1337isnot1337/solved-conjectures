# The sharp distance from the squares to a nontrivial sumset

**Theorem.** Let $`Q=\{j^2:j\in\mathbb Z_{\ge 0}\}`$ and let $A,B$ be sets of nonnegative integers with at least two elements each. Then

```math
 \liminf_{X\to\infty}
 \frac{\lvert ((A+B)\triangle Q)\cap[0,X]\rvert}{\sqrt X}\ \ge\ 1.
```

This is sharp. Take $A=Q$ and $`B=\{0,1\}`$. The added translate meets $Q$ only at 1. The error is therefore asymptotic to $`\sqrt X`$. For a sharpness example with positive summands take $`A=\{j^2-1:j\in\mathbb Z,\ j\ge 2\}`$ and $`B=\{1,2\}`$.

In particular, changing $`o(\sqrt X)`$ squares up to $X$, counting insertions and deletions together, gives a totally primitive set. No set eventually equal to it can be a nontrivial sumset, since a finite change affects the numerator by a bounded amount. This settles the question attributed to Erdős by [Sárközy and Szemerédi, p. 76](https://real-j.mtak.hu/9363/1/MTA_MatematikaiLapok_1965.pdf#page=78), also stated in [Yip, Conjecture 1.1](https://arxiv.org/html/2501.16620v3#S1).

The key fact is finite. A large set of distinct sums with few repetitions among its nonzero differences forces many distinct sums in the **whole** addition table. The proof assigns a weight to each row and column from just one representation per chosen sum.

## 1. A finite inequality

Let $U,V$ be nonempty finite subsets of an abelian group. Set $C=U+V$, $K=|C|$, and let $S$ be a subset of $C$. Suppose $D\ge 1$ bounds the number of ordered representations of every nonzero element as a difference of two members of $S$. We claim

```math
 |S|\ \le\ |U|+|V|+4\sqrt D\,K^{9/10}.                         \tag{1}
```

Choose exactly one pair $`(u,v)\in U\times V`$ for each $s=u+v$ in $S$. Make those pairs the edges of a bipartite graph. Give each vertex weight equal to the square root of its degree, writing $f$ on $U$ and $g$ on $V$. Extend both by zero and put $F=\sum f$, $G=\sum g$.

### The weights have small difference counts

Write

```math
 J(d)=\lvert\{s\in S:s-d\in C\}\rvert,\qquad
 r_f(d)=\sum_u f(u)f(u-d).
```

If $u-d$ belongs to $U$, every selected edge at $u$ gives a sum counted by $J(d)$, since $s-d=(u-d)+v$. These sums are all different, even across rows, by the choice of the edges. Thus

```math
 \sum_{\substack{u\in U\\u-d\in U}} f(u)^2\le J(d),\qquad
 \sum_{\substack{u\in U\\u-d\in U}} f(u-d)^2\le J(-d).
```

Cauchy–Schwarz gives $`r_f(d)^2\le J(d)J(-d)`$. The same holds for $r_g$. All sums below have finite support. In the second moment of $J$, fix the two elements $c,c'$ of $C$ with $c+d,c'+d$ in $S$. If $c=c'$ there are $|S|$ choices for $d$. Otherwise $c-c'$ has at most $D$ representations. Consequently

```math
 \sum_d r_f(d)^2
 \le \sum_d J(d)J(-d)
 \le \sum_d J(d)^2
 \le K|S|+K(K-1)D\le 2DK^2.                                   \tag{2}
```

The weighted sum count $`w(c)=\sum_{u+v=c} f(u)g(v)`$ has total mass $FG$ on $C$. Grouping two representations of the same sum by $u-u'=v'-v$ and applying (2) in both parts gives

```math
 (FG)^2\le K\sum_c w(c)^2
     = K\sum_d r_f(d)r_g(d)
     \le 2DK^3.                                                 \tag{3}
```

### Many edges force large total weights

In any subgraph on $m$ rows and $n$ columns with $e$ edges, two different columns have at most $D$ common rows. Each common row produces two members of $S$ with the prescribed column difference, and different rows produce different ordered pairs. Counting ordered pairs at each row and applying Cauchy–Schwarz gives

```math
 e^2\le m\bigl(e+D n(n-1)\bigr),\qquad e\le m+n\sqrt{Dm}.
```

The second inequality follows from the first by bounding $`(e-m)^2`$ by $e(e-m)$ when $e>m$. Interchanging the parts and taking the geometric mean of the two bounds for the positive excess gives

```math
 e-m-n\le \sqrt D\,(mn)^{3/4}.                                \tag{4}
```

Suppose $`h=|S|-|U|-|V|>0`$. Discard all rows with $`f(u)\lt h/(4F)`$ and all columns with $`g(v)\lt h/(4G)`$, using the original weights. The lost edges at the discarded rows number at most $`\sum f(u)^2\le h/4`$ over those rows, and likewise at the columns. For the remaining subgraph,

```math
 e-m-n\ge h/2,\qquad m\le 4F^2/h,\qquad n\le 4G^2/h.
```

Combining (4) and (3) gives

```math
 h^{5/2}\le 16\sqrt D\,(FG)^{3/2}
          \le 16\cdot 2^{3/4} D^{5/4}K^{9/4}.
```

Since $`16\cdot 2^{3/4}\lt 4^{5/2}`$, this proves (1).

## 2. The conjecture follows directly

For every nonzero difference of squares in $[0,X]$, the number of ordered representations is at most

```math
 D_X=\max_{1\le d\le X}\tau(d)=X^{o(1)}.
```

Indeed, for $i>j$ the factorization $`i^2-j^2=(i-j)(i+j)`$ determines $i,j$ from the first factor and the difference. Reverse the order for a negative difference. The bound on the divisor function follows, for any fixed $`\epsilon>0`$, from $`k+1\le 2^k\le p^{\epsilon k}`$ for sufficiently large primes $p$, absorbing the finite suprema of $`(k+1)p^{-\epsilon k}`$ for the other primes into the constant.

Write $R=A+B$ and $`R(X)=\lvert R\cap[0,X]\rvert`$, with the same convention for other sets. If the symmetric difference had size $`o(\sqrt X)`$ through $X$, then $`A(X)+B(X)=o(\sqrt X)`$. To see this, fix two distinct elements of $B$. For all but finitely many $a$ in $A$, at least one of the two shifts of $a$ is a nonsquare, by the fixed nonzero difference bound. Each such nonsquare counts at most twice, and both shifts of $a\le X$ are at most $X+O(1)$. The other orientation gives the assertion for $B$.

Apply (1) to the two summands truncated at $X$, with $`S=R\cap Q\cap[0,X]`$. Nonnegativity ensures every member of $S$ is covered and $`K\le R(2X)=O(\sqrt X)`$. We obtain

```math
 (1+o(1))\sqrt X=|S|\le A(X)+B(X)+X^{9/20+o(1)}=o(\sqrt X),
```

a contradiction. This already proves total primitivity. The next step obtains the sharp constant, even along subsequences.

## 3. Both summands infinite

Suppose $A,B$ are infinite. Along **any** sequence of $X$ tending to infinity with $`R(X)\le M\sqrt X`$ for a fixed $M$, we claim

```math
 \lvert R\cap Q\cap[0,X]\rvert=o(\sqrt X).                     \tag{5}
```

Only the bound through $X$ is assumed. Fix an integer $t\ge 3$ and partition $[0,X)$ into the $t$ half-open intervals of length $X/t$. For each represented square $`q\le (1-2/t)X`$ choose one representation. Group them by the two intervals of their coordinates. In every nonempty group the two upper endpoints sum to at most $X$.

Fix a positive integer $H$ and consider such a group. Form $U$ from **all** the elements $a$ of $A$ in its first interval by taking $`\lfloor a/H\rfloor`$ and discarding repeats. Form $V$ similarly. For large $X$ the first interval has upper endpoint at most $X-X/t$, since the second upper endpoint is at least $X/t$. Choose one $a$ per occupied cell of length $H$. Each contributes $B(H)$ distinct elements of $R$ in $[a,a+H]$ through $X$, since $H\le X/t$. A point lies in at most two such intervals, as its contributing $a$ values lie in an interval of length $H$ meeting at most two half-open cells. Hence

```math
 |U|\le 2R(X)/B(H),\qquad |V|\le 2R(X)/A(H).
```

Here $H$ is taken large enough that both denominators are positive. Also $`|U+V|\le 2R(X)`$. All the original cross sums lie through $X$, and rounding their two summands down gives either the rounded sum or one less.

Ignore the bounded number of squares $q\le 4H^2$. To each remaining square in the group assign

```math
 s_q=\lfloor a/H\rfloor+\lfloor b/H\rfloor,\qquad
 0\le q-Hs_q\lt 2H.
```

The $s_q$ are distinct because consecutive squares above the cutoff differ by more than $2H$. For a fixed nonzero $d=s_q-s_{q'}$, the nonzero integer $q-q'$ lies within $2H$ of $Hd$. Therefore the set of these $s_q$ has nonzero difference multiplicities at most $`(4H+1)D_X`$. By (1) the number of retained squares in this group is at most

```math
 2R(X)\left(\frac1{B(H)}+\frac1{A(H)}\right)
 + 4\sqrt{(4H+1)D_X}\,(2R(X))^{9/10}.
```

Sum over at most $t^2$ groups and divide by $`\sqrt X`$. First take the upper limit along the given sequence with $t,H$ fixed. The last term vanishes. Then let $H$ tend to infinity. Since both counts diverge, the represented squares through $`(1-2/t)X`$ contribute zero in the limit. The remaining interval contains at most $`(1-\sqrt{1-2/t})\sqrt X+O(1)`$ squares. Letting $t$ tend to infinity proves (5).

If the claimed lower limit in the theorem were less than 1, some sequence would have symmetric difference at most $`(1-\delta)\sqrt X`$ for a fixed $`\delta>0`$. Then $`R(X)\le 3\sqrt X`$ and at least $`\delta\sqrt X`$ squares are represented, contradicting (5).

## 4. A finite summand

Suppose for example that $B$ is finite, with diameter $L>0$. For each sufficiently large represented square $q=a+b$ choose another $b'$ in $B$. Then $a+b'$ is a nonsquare within distance $L$ of $q$. For large squares these neighborhoods are pairwise disjoint. Thus every square through $X-L$, apart from a bounded initial segment, contributes either itself as a missing square or its own distinct added nonsquare through $X$. This proves the lower limit also in this case, completing the proof.
