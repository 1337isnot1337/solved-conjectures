# Finite merger trees can pass through a prescribed square vertex

**Partial theorem for Erdős 414.** Fix a finite rooted tree with $m\ge2$ edges oriented from child to parent. Mark any nonroot vertex $v$ and choose a parity. For $\gg_{\mathcal T}Y/(\log Y)^{2m-1}$ roots $s\le Y$ of that parity, the vertices have distinct positive integer labels such that $v$ has label $s^2$ and $h(n)=n+\tau(n)$ sends every child to its parent. Every label is within a fixed distance of $s^2$, depending on the tree and chosen parity. For large $s$, the marked vertex is the only square among the labels.

For example, take a star with one marked child. For every fixed positive integer $k$, infinitely many squares of each parity have successors shared by at least $k$ distinct nonsquare starts of the opposite parity. For a two-child star, there is a fixed positive odd gap $d$ and infinitely many squares $s^2$ of the chosen parity with $h(s^2-d)=h(s^2)$. This gives an intersection of two distinct trajectories with different starting parities on their first step. The argument does not specify $d=1$. The case in which the square is the tree's root was treated separately. [Trees ending at a square](trees-into-squares.md) · [Original coalescence problem](https://www.erdosproblems.com/414)

## The square row in the scale identities

Use the degree-only sieve bound $R(D)$ and the construction of coprime squarefree pairs $B_j=A_j+2$ from the [preceding proof](trees-into-squares.md). Set $D=2m-1$ and $T=3^{R(D)}$. There is one row for each nonroot vertex. List all possible columns $t_{ij}$ from 1 through $T$, with $t_{vj}$ odd. For each column choose a fresh pair $A_j,B_j$ as in that proof, with at least $T$ designated prime factors of $A_j$ and four of $B_j$. More precisely, designate exactly these numbers and allow up to $R(2)$ further primes on either side. All support primes exceed $100(T+R(2)+m+3)$ and are distinct across the pairs.

Write $a_j=\omega(A_j)$ and $d_j=\omega(B_j)$. Choose $\epsilon_j$ equal to 0 or 1 so that

```math
 d_j-2-\epsilon_j\equiv a_j-(t_{vj}-1)/2\pmod 2 .
```

Take $U_0=\prod_j A_j$ and $u_j=3^{\epsilon_j}U_0B_j/A_j$. We construct odd integers $g_i$ with prime factors only from the pairs, with $g_v$ a square, and integers $b_i$ coprime to every support prime, such that

```math
 b_i=\tau(g_iU_0^2)/U_0^2,
 \qquad
 t_{ij}\tau(g_i u_j^2)=b_i u_j^2 .
```

The following assignments specify the exponent of each support prime in $g_i$. In each row and column reserve two primes of $B_j$ with exponent $A_j-1$. When the scale changes, their divisor-count ratios give $(B_j/A_j)^2$. If $\epsilon_j=1$, reserve one further prime of $B_j$ with exponent zero, contributing a ratio 3. The scale's prime 3 itself also contributes a ratio 3. These two factors supply $9^{\epsilon_j}$ as required by $u_j^2$.

For an ordinary row, use $t_{ij}-1$ primes of $A_j$ to supply the ratio $1/t_{ij}$ by the telescoping assignments $2k-1$ for $1\le k\lt t_{ij}$. Use the remaining numerator and denominator primes to supply 2 and $1/2$ as in the preceding proof. At least one prime remains on each side.

For row $v$, put $t=t_{vj}$. At $(t-1)/2$ primes of $A_j$ use the even exponents $k-1$ for $k=1,3,\ldots,t-2$. Removing the $A_j^2$ part of the scale gives ratios $k/(k+2)$, with product $1/t$. The remaining numerator and denominator prime counts are positive and have the same parity by construction. On each side, partition an odd count into one odd group, or an even count $n$ into two groups of sizes 1 and $n-1$. For a group of odd size $b$, use the even exponents $k-1$ with $k=b,b+2,\ldots,3b-2$. The ratios telescope to 3 on the numerator side and $1/3$ on the denominator side. The sides have the same number of groups, so they cancel. All exponents in $g_v$ are even.

In the baseline divisor count, the two distinguished primes of each $B_j$ supply precisely $A_j^2$ to cancel the denominator $U_0^2$. Every other factor remaining in $b_i$ is smaller than the lower bound on the support primes, by the displayed bounds on group sizes. In particular $b_v$ is odd and all $b_i$ are units at all support primes. These verifications prove both identities.

## Assigning offsets on both sides of the parity change

Choose $e=1$ for an odd square and $e=2$ for an even square. We will label each vertex $i$ by $u_j^2(Gw^2+L_i)$ with $G$ a fixed square and $L_v=0$. Let $P$ be the parent of $v$. The offsets in the subtree rooted at $v$ will be 0 modulo 8. Those outside it will be $A$ modulo 8, where $A=L_P$ is odd and equals 1 modulo 4. For ordinary nonroot vertices $i$, set $f_i$ equal to the exact power of 2 required in $Gw^2+L_i$. In the subtree set $f_i=e^2$. Outside set $f_i=2$ if $e=1$ and $f_i=1$ if $e=2$. Write $c_i=\tau(f_i)b_i$.

At each support prime $p$ let $a_{ip}=v_p(g_i)$, allowing zero. Select an auxiliary prime $q_0$ larger than all prime factors of the $c_i$, all support primes and $D+3$, and congruent to 1 modulo the product over support primes of $p^{1+\max_i a_{ip}}$. Dirichlet's theorem applies to this fixed progression. Choose a large odd $z_0\ge3$ and put

```math
 G=e^2g_vq_0^{z_0-1},\qquad A=\tau(e^2)b_vz_0 .
```

Take $z_0\equiv1\pmod{q_0}$, require $A\equiv1\pmod4$, and take $z_0$ divisible by all odd primes up to $\max(D,3)$. Increase $q_0$ if necessary to exceed $b_v$ before choosing $z_0$. If $P$ is a nonroot vertex, also impose

```math
 e^2g_v+A\equiv p^{a_{Pp}}\pmod{p^{a_{Pp}+1}}
```

at every support prime. All conditions are compatible by the Chinese remainder theorem since the coefficient of $z_0$ in $A$ is odd and is a unit at the support primes. Since $q_0\equiv1$ at their chosen powers, $G$ may replace $e^2g_v$ in these congruences. The integer $G$ is a square with exact 2-part $e^2$.

Put $`M=8\prod_{i\ne v,\ i\text{ nonroot}} c_i`$ times the product of odd primes up to $\max(D,3)$. It is coprime to the support primes and to $q_0$. Choose offsets $L_i\equiv0\pmod M$ inside the marked subtree and $L_i\equiv A\pmod M$ outside, with $L_v=0$ and $L_P=A$. For every other ordinary nonroot vertex, impose

```math
 G+L_i\equiv p^{a_{ip}}\pmod{p^{a_{ip}+1}}
   \quad\text{at each support prime},\qquad
 L_i\equiv1\pmod{q_0}.
```

These are independent progressions for the different offsets. The prescribed parent $P$, if nonroot, already satisfies the support conditions and has $q_0\nmid L_P$. The root itself has no divisor-count constraint.

Choose the unfixed offsets in these progressions so that all are distinct, every child is below its parent, and every ordinary edge difference exceeds $2c_i$ at its source. To see this, contract the edge from $v$ to $P$, order the resulting finite tree with children before parents, and expand the contracted vertex back to the consecutive pair $v,P$. Offsets earlier than the pair can be chosen in reverse order below 0 and those later in forward order above $A$, with arbitrarily large spacing. For every ordinary nonroot vertex $i$ the two ends of its edge are in the same class modulo $M$, since only the marked edge leaves the subtree. We have therefore arranged

```math
 z_i=(L_{p(i)}-L_i)/c_i\in\mathbb N,\qquad z_i\ge2 .
```

Here $p(i)$ denotes its parent. For the two-child star the other child comes before the consecutive pair and hence has negative offset.

## A simultaneous choice of quadratic values

For each ordinary nonroot $i$ choose a fresh odd prime $q_i$ at which $Gw^2+L_i$ has a simple, nonzero root. Avoid all support and auxiliary primes already chosen, primes up to $\max(D,3)$, and all primes dividing $2G$, any nonzero $L_i$, or any nonzero difference of offsets. This is possible by the elementary theorem of Schur on prime divisors of polynomial values. In this case one can see it directly: for a proposed finite set of excluded primes of product $B$, evaluate at $w=L_i Bn$. The remaining factor $1+G L_i B^2 n^2$ has absolute value greater than one for large $n$ and is 1 modulo every excluded prime. A resulting prime outside the set gives a simple nonzero root since it divides neither $2G$ nor $L_i$.

Set $G_i=f_i g_i q_i^{z_i-1}$. Choose a progression of $w$ with $w\equiv1\pmod8$, $w\equiv1$ at $q_0$ and at every odd prime up to $\max(D,3)$, and $w\equiv1$ at all the support prime powers used above. At $q_i$ lift the simple root to satisfy $Gw^2+L_i\equiv G_i\pmod{q_i^{z_i}}$. The progression step may be taken as the product of the specified prime powers. In this progression

```math
 Q_i=(Gw^2+L_i)/G_i
```

is integral, coprime to $G_i$ and coprime to every possible scale $u_j$. At 2, the offset classes give the precise 2-part $f_i$, since an odd square is 1 modulo 8. At the support primes the valuations are exactly $a_{ip}$. At $q_i$ the valuation is $z_i-1$, and at another $q_k$ the numerator is a unit because $L_i-L_k$ is a unit. At $q_0$ it is a unit since $q_0\nmid L_i$. At each remaining small odd prime all offsets are zero modulo the prime and $G$ is a unit. The parameter $w$ itself is coprime to $G$ and to every scale.

As a polynomial in the progression parameter, $w\prod_i Q_i$, with the product over ordinary nonroot rows, has degree $D=2m-1$, positive leading coefficient and no fixed prime divisor. Integrality of the coefficients follows because the progression step is a multiple of each $G_i$. At primes of that step every factor is a unit by the checks above, including $w$ at the lifted roots. All other primes exceed $D$ and the polynomial has unit leading coefficient there. Apply the degree-only sieve to this product. At sufficiently large surviving parameters take $t_{vj}=\tau(w^2)$ and $t_{ij}=\tau(Q_i)$ for the other rows. They occur together in a column because $\tau(w^2)$ is odd, $\tau(w^2)\le3^{\Omega(w)}$ and $\tau(Q_i)\le2^{\Omega(Q_i)}$.

With $u=u_j$, the marked label is the square $s^2=u^2Gw^2$. Its divisor count is

```math
 \tau(g_vu^2)\tau(e^2)z_0\tau(w^2)=u^2 A.
```

For an ordinary nonroot label the divisor count is

```math
 \tau(g_i u^2)\tau(f_i)z_i\tau(Q_i)
   =u^2 c_i z_i=u^2(L_{p(i)}-L_i).
```

These identities verify every edge, including the parity change at the marked square. A dyadic parameter interval of length comparable to $Y$, with a sufficiently small fixed proportionality constant, keeps every possible $`s=u\sqrt G\,w`$ below $Y$. A root occurs at most once per scale, giving the stated count. All offsets and scales come from finite lists. For a two-child star, at least one fixed gap therefore occurs infinitely often.

**Remaining gap.** This construction makes an actual merger across the two parities, with the starts chosen by the construction. A proof for arbitrary prescribed starts would need to bring their trajectories to a common vertex, possibly after many square crossings. [Li's annular criterion](https://arxiv.org/abs/2606.17926)

[Exact sample check of both rows and both choices of the factor 3](check_marked_scales.py)
