# Every colour can have small independent sets at the original growth rate

**Reduction for Erdős 483.** Write $S(k)$ for the largest interval length admitting a Schur-free colouring with $k$ colours. Starting from an extremal colouring, one can make every single colour difficult to remove while preserving the asymptotic ratio $\log S(k)/k$. The operation also works on long progressions up to a growing common difference.

Precisely, for each sufficiently large $k$ there is a Schur-free colouring of an interval $[1,N]$ with $K=k+O(k^{7/16})$ colours and $N\ge S(k)$ such that the following holds. Let $I\subset[0,N]$ be an arithmetic progression with step at most $k^{1/3}$ and at least $\exp(C k^{1/3}\log k)$ vertices, for a suitable absolute $C$. For **each** colour $i$, every subset of $I$ whose positive pairwise distances avoid $i$ has at most $K^{-1/100}|I|$ vertices. In particular this holds on the full vertex interval.

## Construction

Let $t=\lfloor k^{1/16}\rfloor$. Use the [triangle-free graph and integer labels](README.md) with at least $t/2$ vertices, independence number at most $\lceil t^{4/5}\rceil$, labels between 0 and $M=O(t^7)$ and sum-free positive edge differences $D\subset[1,M]$. The labels in that proof have $M=\Theta(t^7)$. Set $s=|D|\le t^2$. Choose a prime

```math
U\lt P<2U,\qquad U=2M+4t^4+10 .
```

Bertrand's postulate gives such a prime. Thus $P=\Theta(k^{7/16})$. Put $N=P S(k)$ and $K=k+P-1$. Start with the following partition of $[1,N]$.

- Colour the multiples of $P$ using any fixed extremal colouring of $[1,S(k)]$, evaluated at their quotient by $P$.
- For each $1\le r<P$, give all integers congruent to $r$ modulo $P$ a separate fresh colour. A nonzero residue differs from its double.

For every one of these $K$ colours we will reserve an entire dilated copy $h_i D$, moving its members out of their starting colours. It is enough to make the reserved copies pairwise disjoint and check that the *union* of each starting class and its own copy is sum-free. Removing the other reserved points from that union then preserves the property.

For each original colour its starting class has residue zero. Any nonzero multiplier $v$ modulo $P$ works for this class. One new point and two old ones cannot form a Schur triple by their residues. The sum of any two elements of $D$ is strictly between zero and $P$, and distinct elements have distinct residues. Thus two new points cannot sum to an old one or differ by a positive old one. Equal new points have difference zero.

For a fresh class with residue $r\ne0$, choose a nonzero $v$ such that in the prime field

```math
2r\notin vD,\qquad
r\notin v(D+D),\qquad r\notin v(D-D).
```

There are at most $s+2s^2$ excluded nonzero multipliers: each nonzero coefficient in these tests excludes one multiplier, and a zero coefficient cannot produce $r$. The choice of $P$ leaves a multiplier. Since $0\notin vD$, two old points cannot differ by a new one. The three displayed exclusions cover respectively old-plus-old, new-plus-new and the difference of two new points. Thus any positive integer dilation congruent to the chosen $v$ works for this class.

It remains to place all copies inside $[1,N]$ and to make them visible on progressions. Let $T=\lfloor k^{1/3}\rfloor$ and $L=\mathop{\mathrm{lcm}}(1,\ldots,T)$. For large $k$ we have $T<P$, so $P$ is coprime to $L$. For each $i\in[1,K]$ choose $1\le w_i<P$ with $L w_i\equiv v_i\bmod P$. Define

```math
B=(K+1)PM,\qquad b_i=B+iP+w_i,\qquad h_i=L b_i.
```

The $b_i$ strictly increase, and $0<|b_i-b_j|<(K+1)P$ for distinct $i,j$. Thus $b_i/\gcd(b_i,b_j)>M$ and the scaled difference sets $b_iD$ are disjoint. Multiplying them all by $L$ preserves disjointness. All the copies lie in $[1,Q]$, where $Q=M\max_i h_i$. From $L\le T!$, we get $\log Q=O(k^{1/3}\log k)$. On the other hand $S(k)\ge 2^k-1$ by colouring by the exponent of 2. Hence $Q<N$ for all sufficiently large $k$. The new classes are sum-free by the mixed-triple check and every colour contains its reserved copy.

## Why every colour costs density

Write $`I=\{a+e j:0\le j<n\}`$ with $e\le T$. Since $e\mid L$, the graph labels $(h_i/e)u_j$ are integers in $[0,Q/e]$. Let $X\subset I$ avoid colour $i$ in its pairwise distances and write $X'$ for its index set in $[0,n-1]$. In each translate of the scaled graph labels, $X'$ can meet at most $\alpha(H)$ labels: two adjacent ones yield original distance in $h_iD$. Counting all integer translates as in the first note gives

```math
\frac{|X|}{n}\le
\left(1+\frac{Q}{en}\right)\frac{\alpha(H)}{|V(H)|}.
```

Taking $C$ sufficiently large in the stated length hypothesis makes $en\ge Q$. The right side is $O(k^{-1/80})$, which is at most $K^{-1/100}$ for large $k$.

Consequently a superexponential family, if one exists, also exists with this small-independence property for **every** colour. Indeed $K/k\to1$ and $N=P S(k)$. Conversely any Schur-free family with $\log N/K$ unbounded already disproves the original conjecture. The same argument preserves the limsup of $\log S(k)/k$ when it is finite since the constructed family is admissible and $\log P=o(k)$.

The construction inserts witnesses in an initial segment of subexponential length. It does not make every subinterval of the *distance values* hard to colour. On the progression of multiples of $P$, for example, all fresh colours disappear as distances. This leaves adaptive changes of modulus and stability of exactly extremal partitions as possible routes. [Finite check of the placement and mixed sums](check_grafting.py)
