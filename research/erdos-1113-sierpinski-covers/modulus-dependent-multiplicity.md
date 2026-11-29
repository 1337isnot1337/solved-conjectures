# A bound on multiplicity at the repeated order itself

For every $c$ strictly between zero and $1/\sqrt2$, and every $K$, there is an arithmetic progression of fourth roots $u$ such that every finite covering set for the Sierpiński number $u^4$ contains at least

```math
\exp\bigl(c\sqrt{\log d \log\log d}\bigr)
```

distinct primes with the **same** order $d>K$ of 16. In particular, if Erdős #1113 has a negative answer, the multiplicity of the primitive prime factors of $2^j-1$ must satisfy the lower growth bound below.

We use the second-moment distortion method of Balister and coauthors as developed for bounded multiplicity by [Klein, Koukoulopoulos and Lemieux, §3](https://dms.umontreal.ca/~koukoulo/documents/publications/covering-systems.pdf). The estimate below weights each multiplicity by its own modulus. For comparison [Filaseta, Ford, Konyagin, Pomerance and Yu, Theorem 5](https://people.math.sc.edu/filaseta/papers/FFKPYcoverings.pdf) construct exact covers above a common threshold $N$ with multiplicity at most $\exp(\sqrt{\log N \log\log N})$.

## A covering-system bound

Fix $C>0$ and $0<c<1/\sqrt2$. Define

```math
h(d)=C\exp\bigl(c\sqrt{\log d \log(2+\log d)}\bigr).
```

There is a bound $D_0(C,c)$ on the minimum modulus of a finite cover whose modulus $d$ occurs at most $h(d)$ times, for every $d$. There is no upper bound imposed on the largest modulus.

**Distorting one coordinate.** Expose the prime-power coordinates of the common period in increasing order of their prime $p$. The forbidden classes at step $p$ are those with largest prime factor $p$. Given earlier coordinates, call the fraction of forbidden cells in the new coordinate $\alpha$. If the surviving cells occupy at least half, sample uniformly among them. Otherwise put twice uniform mass on each surviving cell and spread the remainder uniformly among the forbidden cells. The conditional probability of hitting a forbidden cell is $\max(0,2\alpha-1)\le\alpha^2$. No cell gets more than twice its uniform mass. Consequently a specified congruence on previous coordinates modulo $l$ has probability at most $2^{\omega(l)}/l$, by iterated conditioning. It suffices to make the sum of the expected $\alpha^2$ less than one.

Let $m(d)$ be the actual multiplicity. For positive $a,b$ with all their prime factors below $p$, put $l=[a,b]$, their least common multiple. Bounding $\alpha$ by the sum of the individual forbidden fractions gives

```math
\mathbb E\alpha^2\le
\sum_{j,k\ge1}p^{-j-k}
\sum_{a,b}\frac{2^{\omega(l)}}{l}
m(ap^j)m(bp^k).
```

Indeed the two congruences on earlier coordinates are either incompatible or specify one class modulo $l$. Include $a=1$ and $b=1$.

**Uniform tail.** Pick a fixed $t$ with $c^2<t<1/2$. Write $L=\log p$, $T=\log L$ and $\sigma=tT/L$ for large $p$. Uniformly in $d$,

```math
h(d)\le d^\sigma p^{c^2/(2t)+o(1)}.
```

To check this, put $x=\log d$. For $x\le L^2$, use $\log(2+x)\le(2+o(1))T$ and maximize $c\sqrt{(2+o(1))Tx}-\sigma x$ over $x\ge0$. The maximum is at most $(c^2/(2t)+o(1))L$. For $x>L^2$, the decreasing ratio $\sqrt{\log(2+x)/x}$ is at most $O(\sqrt T/L)=o(\sigma)$. The fixed $C$ is absorbed by the error.

After inserting this majorant twice, the sums over $j,k$ contribute $p^{-2+o(1)}$. The residual double sum over $a,b$ factors over primes $r<p$. At maximum local exponent $e\ge1$ there are $2e+1$ exponent pairs, giving the local bound

```math
1+2\sum_{e\ge1}(2e+1)r^{-(1-2\sigma)e}
\le1+C_1 r^{-1+2\sigma}
```

with an absolute constant $C_1$ for large $p$. The logarithm of the resulting product is $O(p^{2\sigma}\log\log p)=o(\log p)$ by the prime harmonic sum and $2t<1$. Thus for large $p$ the second moment is at most $p^{-2+c^2/t+o(1)}$, summable even over all integers $p\ge2$.

**Removing small moduli.** For each fixed $p$, the double series with $m$ replaced by $h$ converges. For example $h(d)\ll d^{1/8}$ and there are only finitely many earlier primes, giving convergent geometric local sums. Requiring that both $ap^j$ and $bp^k$ exceed $D$ makes this majorant tend to zero at each fixed $p$ as $D\to\infty$. The summable uniform tail just proved allows the sum over all $p$ to tend to zero. For large $D$ the total expected forbidden mass is less than one, proving the covering-system bound.

## Consequence for primitive prime factors

Use the [fourth-root progression](unbounded-cover-size.md) with threshold larger than both $K$ and $D_0$. As in the [order-cover equivalence](realizing-order-covers.md), a finite prime cover restricts on $n=4t+2$ to an integer covering system having all its moduli above this threshold. Its multiplicity must exceed $h(d)$ for some actual modulus $d$. Each class comes from a distinct prime of order $d$.

Write $B(j)$ for the number of primes with multiplicative order of 2 equal to $j$, equivalently the number of primitive prime divisors of $2^j-1$. A negative answer to [Erdős #1113](https://www.erdosproblems.com/1113) therefore implies

```math
\limsup_{j\to\infty}
\frac{\log\max(1,B(j))}{\sqrt{\log j \log\log j}}\ge\frac1{\sqrt2}.
```

Indeed an order $d$ of 16 comes from at most three orders $j=d,2d,4d$ of 2. One occurs for at least a third of the primes counted, and multiplying $d$ by at most four does not change the asymptotic normalization. Let the threshold grow and then take $c$ up to $1/\sqrt2$. The argument does not establish an upper bound for $B(j)$ strong enough to settle the problem.
