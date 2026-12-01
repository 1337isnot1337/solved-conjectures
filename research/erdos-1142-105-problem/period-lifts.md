# Finiteness of useful period multiples for a fixed integer

Every odd $n>2$ divides $2^h-1$ for infinitely many even $h$. This freedom in the cofactor raises a pointwise question about the [moving-exponent method](moving-exponent.md). Does using progressively larger multiples of the binary period keep furnishing rational polynomial factors?

**Theorem.** Fix an odd integer $n>2$. There are only finitely many even $h$ with $n\mid 2^h-1$ for which there exist $k,r\ge1$ satisfying $2^k<n$, $2r\mid h$, and

```math
X^{2r}-T X^r-1\text{ is reducible over }\mathbb Q,
\qquad T=\frac{2^h-1}{n}\,2^{k-h/2}.
```

In fact, if $h>4k$, reducibility requires an odd prime $\ell$ dividing both $k$ and $r$. Thus this factorization can never occur at a positive power-of-two exponent $k$ once $h>4k$. For general $k$, the proof places every surviving $h$ on finitely many explicit smooth curves.

## The denominator restriction

Write $d=(2^h-1)/n$ and restrict to $h>4k$. The rational $T$ has reduced denominator $2^{h/2-k}$ because $d$ is odd. In the rational-root case of the classification, $T=2^v-2^{-v}$ gives $v=h/2-k$ and $d=2^{h-2k}-1$. It would follow that

```math
n=2^{2k}+\frac{2^{2k}-1}{2^{h-2k}-1},
```

strictly between two consecutive integers. This eliminates the rational-root case.

Otherwise the classification supplies an odd prime $\ell\mid r$ and a positive dyadic rational $c$ with $T=L_\ell(c)$. The reduced denominator of $L_\ell(c)$ equals the reduced denominator of $c$ raised to the power $\ell$. Thus $\ell\mid h/2-k$. Since $r\mid h/2$, we obtain $\ell\mid k$ as well. For each fixed $k$ this leaves only finitely many possible primes.

## A smooth curve for each remaining prime

Fix $k$ and such a prime $\ell$. Put $z=2^{h/(2\ell)}$ and $b=z-z^{-1}$. The characteristic roots for the Lucas trace at $b$ are $z$ and $-z^{-1}$, so $L_\ell(b)=z^\ell-z^{-\ell}$. Since $T=(2^k/n)(2^{h/2}-2^{-h/2})$, the pair $(c,b)$ is a point with coordinates in $\mathbb Z[1/2]$ on the affine plane curve

```math
n L_\ell(C)-2^kL_\ell(B)=0 .
```

Every complex critical value of $L_\ell$ is $2i$ or $-2i$. To verify this, write $C=u-u^{-1}$ for nonzero complex $u$. Then $L_\ell(C)=u^\ell-u^{-\ell}$. Away from $u^2=-1$, a zero of the derivative requires $u^{2\ell}=-1$ and gives the stated values. At $u^2=-1$ the ratio of derivatives is evaluated by cancellation:
```math
L'_\ell(C)=\ell u^{1-\ell}\frac{u^{2\ell}+1}{u^2+1}.
```
The quotient of polynomials at $u^2=-1$ equals $\ell$, since $\ell$ is odd. These points are therefore regular for $L_\ell$.

An affine singularity of the plane curve would make both derivatives vanish, requiring $n(\pm 2i)=2^k(\pm 2i)$. This is excluded by $n>2^k$. The degree-$`\ell`$ homogeneous part at infinity is $nC^\ell-2^kB^\ell$. It has $\ell$ distinct zeros on the projective line and is nonsingular there, as is also immediate from its two partial derivatives. The projective curve is smooth. It is geometrically irreducible, since any two positive-degree components would intersect by Bézout, producing a singular point, and a repeated component would also be singular.

The affine curve has $\ell\ge3$ distinct points at infinity. Siegel's theorem gives only finitely many points with both coordinates in $\mathbb Z[1/2]$. Finally $b=2^{h/(2\ell)}-2^{-h/(2\ell)}$ is strictly increasing with $h$, so each point yields at most one $h$. There are finitely many allowed $k$, finitely many choices of $\ell$ for each $k$, and finitely many omitted $h\le4k$. This proves the theorem. [Siegel's theorem as stated by Alvanos, Bilu and Poulakis](https://arxiv.org/abs/0907.2097)

The finiteness is pointwise in $n$. A [hyperelliptic refinement](effective-lifts.md) gives an explicit cutoff as a function of $n$ and also handles the two binomial substitutions. Existence of a useful multiple at every $n$ remains open.
