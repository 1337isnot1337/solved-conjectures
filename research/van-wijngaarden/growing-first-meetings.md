# Genuine first meetings at a growing prescribed depth

Write $s_j(n)=\sigma^j(n)$ and $s_0(n)=n$. Put $L=\log\log X$ and, for sufficiently large $X$, let
```math
K=\left\lfloor\frac{\log L}{16\log\log L}\right\rfloor .
```
**Partial theorem.** Outside a single set of $o(X)$ starts in $[X/2,X]$, the following holds simultaneously for **every** integer $1\le k\le K$. There are nearby smaller and larger starts whose first common orbit value with $n$ is exactly $s_k(n)$, reached at step $k$ on both paths. More precisely, put
```math
d_k=\left\lfloor\left(\frac{L}{16(k+1)}\right)^{k+1}\right\rfloor,\qquad
H_k=\lfloor\exp(d_k/4)\rfloor .
```
On each side there are at least $H_k$ partners within distance $X/H_k$, with pairwise distinct values at step $k-1$ on that side. The actual first common value exceeds $(3/16)X2^k$. The same count holds inside any prescribed subset of permitted starts in the interval with an absolute exception of $o(X)$ members, uniformly over the subset.

The [fixed-depth proof](prescribed-mergers.md) used a limiting normal law whose statement fixes $k$ before $X$ grows. Here the depth grows with $X$. We give uniform estimates for both the number of possible endpoints and the number of histories that could have joined one step too soon.

## Typical inverse histories

All iterates through step $K$ from starts at most $X$ are bounded by $Y=X(C_1L)^K\le X^2$, using $\sigma(v)/v\ll\log\log v$ for $v\ge3$. In particular $\log(Y/X)=o(L)$. With an absolute $c>0$,
```math
\#\{v\le Y:\Omega(\sigma(v))>D\}\le Y\exp(C_2L-cD/L).
```
To verify this, take $r=\lceil L\rceil$ and $w=(3/2)^{1/r}$. Bound $\sum_{v\le Y}w^{\Omega(\sigma(v))}$ by $Y$ times the reciprocal Euler product of this multiplicative function. In its logarithm the terms from powers of exponent at least 2 contribute $O(1)$, since $w^{\Omega(\sigma(p^e))}\le(2p^e)^{1/4}$ for large $X$. On primes, Hölder gives
```math
\sum_{p\le Y}\frac{w^{\Omega(p+1)}}p
 \le \left(\sum_{p\le Y}1/p\right)^{1-1/r}
 \left(2\sum_{a\le Y+1}\frac{(3/2)^{\Omega(a)}}a\right)^{1/r}
 \ll L .
```
The last reciprocal sum is $O((\log(Y+1))^{3/2})$ by its Euler product. Markov's inequality proves the tail bound.

Retain starts with $\Omega(n)\le D_0=16L$, and impose the thresholds
```math
D_1=AL^2,\qquad D_j=D_1\big(AL(\log L)^3\big)^{j-1}\quad(1\le j\le K)
```
on $\Omega(s_j(n))$. Here $A$ is a sufficiently large absolute constant. The initial condition discards $O(Xe^{-c_0 L})$ starts by the moment bound for $(3/2)^{\Omega(n)}$.

For a prescribed retained value at time $j$, the number of predecessor histories satisfying the thresholds through $j$ is at most
```math
B_j=\exp\!\left(C_3(\log L)^2\sum_{i=1}^jD_i\right),\qquad B_0=1 .
```
Indeed assign the at most $D_i$ labelled prime occurrences in a target value to ordered slots for the factors $\sigma(p^e)$ of a predecessor. There are at most $\ell^\ell$ assignments for $\ell$ occurrences, and each nonempty slot admits at most $D_{i-1}$ possible exponents by the **preceding** retained bound. Once the exponent is fixed, the value of the slot determines at most one prime. Since $\log D_K=O((\log L)^2)$ for every fixed $A$ and all sufficiently large $X$, multiplying the bounds backwards gives the assertion. The constant $C_3$ can be chosen absolute independently of $A$ by increasing the threshold for $X$.

At the first violation at step $j$, there are at most $Y\exp(C_2L-cD_j/L)$ preceding values, each with at most $B_{j-1}$ retained histories. Take $A$ large at $j=1$. For $j\ge2$, $D_j/L=A(\log L)^3D_{j-1}$ dominates $\log B_{j-1}+C_2L+\log(Y/X)$. The discarded starts over all steps number $O(KXe^{-c_4 L})$ for some $c_4>0$.

Finally put $z_0=\exp(\exp(L/4))$. Discard retained histories in which a prime $q>z_0$ occurs twice in any one intermediate integer. The total cost is at most
```math
(K+1)B_KY\sum_{a>z_0}a^{-2}=o(X).
```
Here $\log B_K=\exp(o(L))$, whereas $\log z_0=\exp(L/4)$. All large primes will now occur with exponent one.

## A family of prime divisors that survives every step

Fix $k\le K$, set $T=L/(2(k+1))$, and let $z_i=\exp(\exp(L/4+iT))$ for $0\le i\le k+1$. In the bottom interval $(z_0,z_1]$ keep all primes, calling their set $S_0$. In interval $(z_i,z_{i+1}]$ keep a prime $p$ in $S_i$ if $p+1$ has at least $T/8$ distinct prime factors from $S_{i-1}$. Uniformly in the chosen $k$ and $i$, each retained set has reciprocal sum at least $T-C_4$ for an absolute constant $C_4$.

Here are the sieve details. Each interval has reciprocal prime mass $T+O(1)$ by Mertens' estimate. For a set $S$ in the previous interval with mass $s\ge T-C_4$, independently allow each prime in $S$ with probability $1/2$ and allow all other primes. An odd prime $p$ with fewer than $T/8$ prime factors from $S$ in $p+1$ has probability at least $2^{-T/8}$ of having every prime of $(p+1)/2$ allowed. For $z_i\le u\le z_{i+1}$, Ford's Corollary 3, summed over the factor count as in the [second-iterate proof](component-representatives.md), bounds the expected count through $u$ by
```math
\ll \frac{u}{(\log u)^2}
 \exp\!\left(\sum_{q\le u}1/q-s\right)
 \prod_{q\in S}\frac{1+e^{1/q}}2
 \ll \frac{u}{\log u}e^{-s/2}.
```
The last estimate uses $\log((1+e^{1/q})/2)=1/(2q)+O(1/q^2)$. Thus excluded primes in this interval have reciprocal mass $O((1+T)2^{T/8}e^{-(T-C_4)/2})=o(1)$ by partial summation. Choose $C_4$ larger than the uniform Mertens error plus 1. The induction closes without accumulating a loss at each step. [Ford, Corollary 3](https://arxiv.org/pdf/2101.03440#page=3)

For all but $O(X/T)$ integers $n\le X$, at least $T/8$ primes of $S_k$ divide $n$. Indeed the mean of the number of these divisors is $T+O(1)$ and its variance is $O(T)$. Counting multiples of each prime and of each pair gives these estimates with rounding errors $O(z_{k+1}^2/X)=o(1)$ in the normalized moments, since $\log z_{k+1}=\exp(3L/4)$. Summing the exception over $k\le K$ costs $O(XK^2/L)=o(X)$.

Start with those primes dividing $n$ and follow the retained factors of $p+1$ one interval down at each step. Every parent occurs exactly once in the current iterate. Its $p+1$ is therefore a factor of the next iterate. Two distinct parents cannot share a retained child, since its square would then divide that next iterate. Induction now gives at least $d_k=\lfloor(T/8)^{k+1}\rfloor$ distinct prime factors of $s_k(n)$. At every preceding level there is an odd prime occurring exactly once, so $s_1(n),\ldots,s_k(n)$ are even.

## Genuine meetings, with no earlier coincidence

Counting multiples of squarefree products of $d_k$ primes shows there are at most
```math
Y\left(\frac{e(L+O(1))}{d_k}\right)^{d_k}\le X e^{-d_k}
```
possible endpoints. Uniformly, $d_k/L\to\infty$ and $\log(Y/X)=o(L)$. At the preceding level $\log B_{k-1}=o(d_k)$, also uniformly. For $k\ge2$, the inverse bound gives $\log B_{k-1}\le L^k(C(\log L)^3)^k$. Its ratio to $d_k$ is at most
```math
L^{-1}\big(C'(k+1)(\log L)^3\big)^{k+1}\le L^{-1/2}
```
for sufficiently large $X$ by the choice of $K$. For $k=1$ use $B_0=1$.

Cut the interval into $O(H_k)$ bins of width at most $X/H_k$. Within each bin sort the retained permitted starts with a common endpoint. Each value at the preceding level occurs at most $B_{k-1}$ times. Discard the first and last $\lceil(H_k+1)B_{k-1}\rceil$ entries per list for the purpose of choosing centers. Each remaining center has at least $H_k$ different preceding values other than its own on both sides. The endpoints count bounds the cost by $O(XH_k^2B_{k-1}e^{-d_k})$, which sums to $o(X)$ over all $k\le K$.

Each chosen pair has exactly the common first meeting asserted. Synchronous equality at time $k$ precludes any equality at unequal indices by strict increase, and equality before $k$ at equal indices would propagate to step $k-1$. The [even-run growth bound](merger-heights.md) applied from $s_1(n)>X/2$ gives $s_k(n)>(3/16)X2^k$ for $k\ge2$. For $k=1$ use $s_1(n)>X/2$ directly.

The depth and the partners may vary with $X$. The argument establishes actual late first meetings for these chosen pairs. It leaves the fate of each prescribed pair of starts in the [full conjecture](README.md) open.
