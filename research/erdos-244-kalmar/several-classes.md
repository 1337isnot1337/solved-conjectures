# Concentration in several residue classes

Fix a compact interval $[A,B]$ of real bases with $1<A<B$, a constant $c>0$ and a fixed positive exponent $t$. Write $u_k=\lfloor C^k\rfloor$ and $T(W)=W/\varphi(W)$.

**Theorem.** Suppose that for infinitely many $K$ there are integers $W\le\exp(cK)$, with $T(W)$ tending to infinity, and at most $T(W)^t$ residues modulo $W$ containing at least $(\theta-o(1))K$ of the first $K$ floor powers, where $0<\theta\le1$. The set of such bases has Hausdorff dimension at most $1-\theta$. In particular it has dimension zero if the residues capture all but $o(K)$ exponents. The sets of residues as well as their cardinalities can change with $K$.

**Reducing the modulus.** Let $d$ be the product of the distinct primes dividing $W$ up to $\sqrt K$. The primes beyond $K$ contribute $O(1/\log K)$ to the sum of their reciprocals because $W\le\exp(cK)$ and every such prime uses at least $\log K$ of its logarithm. The primes between $\sqrt K$ and $K$ contribute $O(1)$ by Mertens' estimate for reciprocal primes. Consequently $T(W)\ll_c T(d)$, and $d$ tends to infinity along our subsequence. Chebyshev's bound gives $\log d=O(\sqrt K)$. Projection to $d$ preserves the captured terms. The number $r$ of projected residues satisfies

```math
r\le T(W)^t\ll_{c,t} (1+\log d)^t .
```

Here even the elementary bound $T(d)\ll1+\log d$ suffices (Mertens' product bound, using primes up to $d$). For encoding the set we can use the stronger bound $r\ll_{c,t}(1+\log K)^t$ by applying that product bound only up to $\sqrt K$. Thus the sum of the costs of recording $d$ and the residue set, at most $O((1+\log K)^t\sqrt K)$ natural-log units, is $o(K)$. In particular $\log(r+1)=o(\log d)$ uniformly as $d$ grows.

**Sampling separated exponents.** Restrict temporarily to a base interval $[a,b]$ inside $[A,B]$ and fix $0<\gamma<1$. Use a step length

```math
L=\left\lfloor\frac{(1-\gamma)\log d}{\log b}\right\rfloor.
```

Along the subsequence $L$ tends to infinity and is $o(K)$. Partition indices between $L$ and $K$ by their residue modulo $L$. Some progression has at least the overall captured fraction there, hence at most $(1-\theta+o(1))K/L$ bad sampled positions. Discarding the first $L$ indices affects the overall fraction by $o(1)$. The progression begins by $2L$ and ends after $K-L$.

Given $u_j=m$ at a sampled index $j\ge L$, all next sampled floors come from the values of $x^{1+L/j}$ for $m\le x<m+1$. Their interval has length at most

```math
(1+L/j)(b^j+1)^{L/j}\le4b^L.
```

For sufficiently large $d$ the span of the possible floors is less than $d$. At a good sampled position this gives at most $r$ choices. At a bad one it gives at most $4b^L+2$. Recording the starting floor costs $O(L)$, the progression costs $O(\log L)$, and the good/bad pattern costs $O(K/L)$. Each of these costs is $o(K)$. Every good continuation together costs at most $(K/L+1)\log(r+1)=o(K)$. The bad continuations together cost at most

```math
(1-\theta+o(1))(K/L)\log(4b^L+2)
=(1-\theta)K\log b+o(K).
```

The last sample restricts the base to an interval of diameter at most $a^{-K+o(K)}$, by the mean value theorem. The Hausdorff limsup cover gives the dimension bound $(1-\theta)\log b/\log a$ on $[a,b]$. For clarity about uniformity, one may first bound the allowed discrepancy in the captured fraction by a fixed $\epsilon$, require $d$ above a fixed threshold and replace each term tending to zero with this error allowance. Summing over $K$, sending the threshold to infinity and $\epsilon$ to zero gives the stated bound. Cover $[A,B]$ by finitely many small intervals on which $\log b/\log a$ is arbitrarily close to one. This finishes the proof.

**Consequence for the prime sumset.** Suppose the residue sets capture $K-o(K)$ exponents and have $r_W=o(T(W))$ classes before projection. These conditions force $T(W)$ to infinity. After the smooth projection above there are at most $r_W=o(T(d))$ classes. For $X=\lfloor C^K\rfloor$, a prime coprime to $d$ added to a captured shift can occupy at most $r_W\varphi(d)$ residue classes. The corresponding count up to $X$ is at most

```math
r_W\left(\frac{X}{T(d)}+d\right)=o(X).
```

Here $\log d=O(\sqrt K)$ and $r_W$ is at most a power of $\log K$. Primes dividing $d$ contribute $O(K\log d)$ integers. The other $o(K)$ exponents contribute $o(K)\pi(X)=o(X)$. The exponent zero costs at most one further prime translate. This would give a counterexample, and the theorem confines all such bases to a dimension-zero set.

The estimate counts possible floor values at widely spaced exponents. It does not bound how much prime divisibility different pairs of shifts can share in the absence of a common collection of residue classes.
