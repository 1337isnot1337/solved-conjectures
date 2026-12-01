# Exact two-base completions near powers of seven

Write $S_p$ for the nonnegative integers whose base-$`p`$ digits are at most $(p-1)/2$. There are arbitrarily large integers in $S_3\cap S_5$ whose base-7 expansion begins with a 1 followed by at least

```math
\tfrac12\log_7\log n-O(1)
```

zeros. In fact their ternary and quinary expansions also start with 1 followed by at least $\tfrac12\log_p\log n-O(1)$ zeros for their respective bases. The lower base-7 digits remain unrestricted. A finite-scale version below gives a counting bound for any prescribed prefix length. The ingredients are elementary interval covering and simultaneous approximation.

## Interval of differences

For an odd prime $p$, let $A_p(i)$ consist of the integers with $i$ allowed digits, padded with leading zeros. Its extremes are 0 and $(p^i-1)/2$. If $P=p^i$, $Q=q^j$, $P/p\le Q$ and $Q/q\le P$, then

```math
A_p(i)-A_q(j)=\left[-(Q-1)/2,(P-1)/2\right]\cap\mathbb Z.
```

Reflecting the second set about its endpoints turns this into a sumset question. Collect all digit place values from the two bases, with each power of $p$ repeated $(p-1)/2$ times and likewise for $q$. Suppose the next distinct value is $w$. Each base contributes at least $(w-1)/2$ in smaller coins. Indeed, the first power of that base at least $w$ is at least $w$ even if it is the first omitted power. The scale conditions ensure this power is at most the first omitted power. The sum of smaller allowed coins telescopes to half of this power minus one half. Thus $w$ is at most one plus the preceding total. Adding its copies to the already covered interval of integers leaves no hole. Starting at zero proves the formula.

## A common integer above two different starting points

Let $u,v$ be integers and $R$ an integer with $R\ge20(1+\lvert u-v\rvert)$. There exists an integer $x$ for which

```math
x-u\in S_3\cap[R,85R],\qquad x-v\in S_5\cap[R,85R].
```

Choose $Q$ the least power of 5 at least $R$, then $P$ the least power of 3 at least $Q$. If $P/Q>9/4$, replace $(P,Q)$ by $(3P,5Q)$. This puts $1\le P/Q\le9/4$ in either case and $R\le Q<25R$. Put $s=1$ for $P/Q\le7/5$ and $s=2$ otherwise. Intersect the two integer hulls

```math
[u+P,u+P+(P-1)/2],\qquad[v+sQ,v+sQ+(Q-1)/2].
```

When $s=1$, the quantities $3P/2-sQ$ and $(s+1/2)Q-P$ are at least $Q/10$. For $s=2$ the same inequalities follow from $7/5<P/Q\le9/4$. The slack absorbs the displacement $\lvert u-v\rvert$ and the half-unit endpoint rounding. The hulls therefore intersect. The difference formula, with $P/3\le Q$ and $Q/5\le P$, turns that intersection into an actual common point of the digit sets with heads $P$ and $sQ$. Both additions to $u,v$ belong to $[R,85R]$.

## A quantitative supply of nearly coincident powers

For $0<\eta\le1/2$ and an integer $T\ge1$, at least

```math
\frac{T+1}{2\lceil1/\eta\rceil^2}-\frac12
```

distinct integers $1\le k\le T$ satisfy $\lVert k\log 7/\log p\rVert\le\eta$ for both $p=3,5$. Here the norm is distance to the nearest integer. Partition the unit torus into $m^2$ equal squares for $m=\lceil1/\eta\rceil$ and place the $T+1$ points indexed by $0,\ldots,T$ in them. Cauchy–Schwarz gives at least $((T+1)^2/m^2-(T+1))/2$ unordered pairs in common squares. Each positive difference accounts for at most $T+1$ pairs. This argument needs no linear independence hypothesis about the two logarithmic ratios.

For such $k$, put $X=7^k$, $U=3^a$ and $V=5^b$, taking $a,b$ nearest to the corresponding logarithms of $X$. For $\eta\le1/4$ one has $\lvert U-X\rvert,\lvert V-X\rvert\le3\eta X$ by exponentiation. Take $R=\lceil20(1+6\eta X)\rceil$ in the preceding lemma with $(u,v)=(U,V)$. It gives

```math
X\lt x\le X+1800+10300\eta X.
```

Indeed $R\ge20+120\eta X$ and $R\le21+120\eta X$. Also $x-U$ and $x-V$ are positive and at most $85R$. For sufficiently small absolute $\eta$ and sufficiently large $X$, these increments lie below $U$ and $V$. Their digits then occupy only positions below the respective leading ones, so $x\in S_3\cap S_5$.

Taking $T=m^2$ in the usual pigeonhole argument with $m^2+1$ points gives a nonzero $k\le m^2$ with both errors at most $1/m\le1/\sqrt{k}$. These $k$ are unbounded because $\log 7/\log 3$ is irrational. Along this subsequence $x$ lies above each of $U,V,X$ by at most a constant times $X/\sqrt{k}$. In base $p$, an increment less than $p^{a-L}$ below the leading power $p^a$ leaves the next $L$ digits zero. Since $k$ is comparable to $\log x$, the three simultaneous leading-zero bounds follow.

For a fixed nonnegative integer $L$, take $\eta=7^{-L}/40000$. Once $X>7200\cdot7^L$, the increment above $X$ is strictly less than $X/7^L$, and the ternary and quinary increments are smaller than their leading powers. Thus at least a constant times $T7^{-2L}$ distinct base-7 exponents $k\le T$ admit such an $x$ with at least $L$ zero digits following its leading base-7 digit, once $T$ is sufficiently large in terms of $L$. Different exponents give different integers. This proves a growing prefix constraint at fixed small primes. Infinitude in Erdős #376 requires control of every remaining base-7 digit in at least one integer at arbitrarily large scales. [Full conjecture](https://www.erdosproblems.com/376)
