# Nearby starts with a prescribed first meeting time

Write $s_i(n)=\sigma^i(n)$ and $s_0(n)=n$. The first common value of two orbits is their least common integer. All starting integers below are at least 2.

**Partial theorem.** Fix an integer $k\ge1$ and $0\lt c\lt k/(2(k+1)!)$. Put $L=\log\log X$ and

```math
H=\left\lfloor\exp\!\left(cL^{k+1}\log L\right)\right\rfloor .
```

For all but $o_k(X)$ starts $n$ in $[X/2,X]$ (with $c$ fixed), each side of $n$ contains at least $H$ other starts at distance at most $X/H$ whose first common value with $n$ is $s_k(n)$, reached at step $k$ from both starts. On either side the partners can be chosen to have pairwise distinct values at step $k-1$. The same assertion holds inside **any** set of permitted starts in the interval, discarding $o_{k,c}(X)$ members in absolute number, uniformly over that set.

The starting pair in the full conjecture is prescribed. Here the partners are chosen after $n$ is given. For a small example at depth five, direct divisor summation gives the following three paths. Their only shared value in the displayed prefixes is 1920.

| Start | Step 1 | Step 2 | Step 3 | Step 4 | Step 5 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 73 | 74 | 114 | 240 | 744 | 1920 |
| 94 | 144 | 403 | 448 | 1016 | 1920 |
| 217 | 256 | 511 | 592 | 1178 | 1920 |

## How many endpoints can typical starts reach?

For each fixed $j\ge1$, the number $\omega(s_j(n))$ of distinct prime factors is asymptotic in probability to $L^{j+1}/(j+1)!$ for $n\le X$. This is an immediate consequence of the limiting normal law in Theorem 4 of De Koninck and Kátai. Choose a constant $a$ strictly between $2c/k$ and $1/(k+1)!$. All but $o(X)$ starts have $\omega(s_k(n))\ge d=\lfloor aL^{k+1}\rfloor$. Every iterate through step $k$ is at most $Y=X(1+2\log X)^k$ for $X$ sufficiently large, using $\sigma(t)\le t(1+\log t)$ and $Y\le X^2$. [De Koninck and Kátai, Theorem 4, pp. 28–29](https://ac.inf.elte.hu/Vol_046_2017/027_46.pdf#page=2)

An integer with at least $d$ distinct prime factors has a squarefree divisor with exactly $d$ prime factors. Counting multiples of all these divisors and using the reciprocal-prime sum gives the following upper bound on the number $V$ of possible typical endpoints.

```math
V\le \frac{Y}{d!}\left(\sum_{p\le Y}\frac1p\right)^d
  \le Y\left(\frac{e(L+O(1))}{d}\right)^d
  \le X\exp\!\left(-(ka+o(1))L^{k+1}\log L\right).
```

The gain $\log L$ in the exponent will dominate the cost of excluding earlier meetings.

## How many starts can already have met at the preceding step?

For fixed $j$ we use $\Omega(s_j(n))=O_j(L^{j+1})$ off a set of $o(X)$ starts, with $\Omega$ counting prime factors with multiplicity. Here is how to obtain the multiplicity bound from the estimates in the proof of the same paper. This detail matters because its Theorem 4 is stated for distinct factors. [De Koninck and Kátai, construction (4.2)–(4.15), pp. 30–34](https://ac.inf.elte.hu/Vol_046_2017/027_46.pdf#page=4)

In their decomposition $s_i(n)=A_iB_i$, the factors are coprime and $B_i$ is squarefree. Initially $\log A_0=o(L)$ on their retained set. At stage $i\ge1$ the part $U_i$ of $\sigma(B_{i-1})$ supported on primes at most $L^{2i}$ has $\log U_i=O_i(L^i\log L\log\log L)$ outside $o(X)$ starts. The remaining part of $\sigma(B_{i-1})$ is squarefree there. These are the small-prime and repeated-large-prime estimates used in (4.5)–(4.7), (4.11)–(4.14) and their iteration preceding (4.15). The common prime factors of the remaining squarefree part and $\sigma(A_{i-1})$ have product at most $\sigma(A_{i-1})$. Absorbing those primes into $A_i$ therefore gives

```math
A_i\le \sigma(A_{i-1})^2 U_i,\qquad
\log A_i=O_i(L^i\log L\log\log L).
```

The second assertion follows by induction using $\sigma(t)\le t^2$. As $B_i$ is squarefree, the excess $\Omega(s_i(n))-\omega(s_i(n))$ is at most $\log A_i/\log 2=o(L^{i+1})$. Combining this with Theorem 4 proves the required upper bound. The intersection of the retained sets for $1\le j<k$ still discards only $o_k(X)$ starts.

The [elementary inverse estimate](entry-times.md) gives at most $\exp(C L\Omega(y))$ possible predecessors for each value $y\le X^2$. Consequently for any prescribed value at time $k-1$ the number of retained starting integers is at most

```math
B=\exp\!\left(O_k\!\left(L\sum_{j=1}^{k-1} L^{j+1}\right)\right)
 \le \exp(O_k(L^{k+1})).
```

Take $B=1$ for $k=1$. The estimate only counts paths satisfying the retained bounds at every time. It follows by working backwards one level at a time.

## Selecting branches on each side

Cut $[X/2,X]$ into $O(H)$ half-open intervals of length at most $X/H$, including the right endpoint in the last one. In each interval list the retained permitted starts with a common value $s_k(n)=y$, in increasing order. At most $B$ entries have any one value of $s_{k-1}$. After discarding the first and last $\lceil(H+1)B\rceil$ entries of each list, every remaining $n$ has at least $H$ different preceding-step values on **each** side, even after omitting its own preceding-step value. Choose one partner for each of these values. All partners lie within $X/H$.

The total number discarded at this last stage is
$O(H^2BV)=o(X)$, since $2c<ka$. This count holds for every set of permitted starts.

Finally, two paths with the same value at step $k$ and different values at step $k-1$ first meet at step $k$, even when the two iteration counts may differ. An earlier meeting at equal indices would propagate to step $k-1$. A meeting at different indices would give a repeated value on the common tail after further iteration, whereas $\sigma(t)>t$ for $t\ge2$. This proves the assertion.

## Related results and the remaining gap

Previous records treat prime starts and a first meeting at the second iterate, including two-sided short intervals. Their prime-density assertion and the integer-density assertion here concern different populations. Pollack proved that ratios of pairs with equal first divisor sums are dense in the positive reals. Akande bounds unrestricted fibers of fixed iterates. The counting argument above uses separate bounds for the typical last and penultimate levels. [Prime-start record](https://doi.org/10.5281/zenodo.24721351) · [Pollack, Theorem 1](https://www.pollack-math.net/preimages-maier3.pdf) · [Akande, Theorem 1](https://arxiv.org/abs/2401.04073)

In particular, all but $o(X)$ integers through $X$ meet an orbit from a smaller integer, even with the meeting depth specified in advance. The natural-density statement follows by dyadic summation. The descent reduction for the full problem needs a smaller partner for **every** $n>2$. The exceptional integers may contain the least members of additional components. [Open Proof Network descent reduction](https://openproofnetwork.org/nodes/erdos-412/erdos-412/) · [Full conjecture](README.md)
