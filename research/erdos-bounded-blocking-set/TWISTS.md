# Bounded blocking sets for spreads with semilinear directions

This continues [Erdős problem 1159](https://www.erdosproblems.com/1159), [issue #803](https://github.com/1337isnot1337/solved-conjectures/issues/803). The [1983 paper by Erdős, Silverman and Stein, Question 1](https://www.renyi.hu/~p_erdos/1983-07.pdf#page=1) asks for an absolute $C$ such that every finite projective plane has a point set $B$ with $`1\le \lvert B\cap L\rvert\le C`$ on each line $L$. This note gives a partial result for spreads with a bounded number of semilinear exponents. Their dimension over the kernel may tend to infinity.

For André planes over a fixed base field of size $q\ge 3$, [Heinz1729, *Cross-repair*, Appendix D, Theorem 1](https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/136907eb62ee5a6459ef9aad180c9b623e67cde0/archive/milestones/cross/Cross-repair.html) already gives $q+1$ for **all** assignments, using just two graphs and one point at infinity. This improves on applying the general estimate below with $m=q-1$. See [the comparison and graph criterion](ANDRE.md) for the scope when the base varies.

## Theorem

Let $p$ be prime, $n,e\ge 1$, $K=\mathbb F_{p^n}$ and $V=K^e\oplus K^e$. Take a spread of the underlying prime-field space. Its members partition the nonzero vectors, with zero also in each member. Assume one member is vertical and every other member has the form

```math
 U_{A,t}=\{(x,A x^{[t]}) : x\in K^e\},
 \qquad A\in M_e(K),\qquad t\in T\subseteq\mathbb Z/n\mathbb Z ,
```

where $x^{[t]}$ applies the $p^t$ power coordinatewise, with exponents taken modulo $n$. Zero maps can be assigned any available exponent. Lines are translates of these subspaces with the usual projective completion. Put $m=\lvert T\rvert$, $L=\mathrm{lcm}(1,\ldots,m)$, $s=eL$, and $R_s=(p^{s+1}-1)/(p-1)$.

**There is a point set meeting every projective line between one and $1+\max(p^{es},mR_s p^s)$ times. When $n>s$ the bound is $1+mR_s p^s$.** The bound is uniform in $n$, the spread and the choice of the $m$ exponents, for bounded $p,e,m$. In particular the exponents need not be small or have small pairwise differences.

For a single exponent an additive change of coordinates reduces to the [linear spread theorem](README.md). With several exponents there may be no large field of scalars preserving all directions. We will choose scalars separately for each exponent and control the intersections of *every* resulting set with *all* directions.

## Avoiding large fixed fields

There exists an integer $k$ with

```math
 g_t=\gcd(n,k-t)\mid L \qquad (t\in T).
```

Indeed, for each prime $\ell$ dividing $n$ let $b$ be the largest exponent with $\ell^b\le m$. If $\ell^{b+1}\mid n$, choose a residue modulo $\ell^{b+1}$ outside the at most $m$ residues of $T$. Combine these choices by the Chinese remainder theorem. The $\ell$-adic valuation of each $g_t$ is at most $b$, whether a choice was required or not. This proves the claim, including $m=1$ with $L=1$. The same proof below works with $s=e\max_t g_t$ for any given $k$.

For every $c\in K^\times$ use the prime-field subspace

```math
 W_c=\{(x,c x^{[k]}): x\in K^e\}.
```

Its intersection with a direction has prime-field dimension at most $s$. For the vertical direction it is zero. For $U_{A,t}$ substitute $v=x^{[t]}$. Then

```math
 v^{[k-t]}=c^{-1} A v .
```

Take a maximal $K$-independent list of solutions. For any solution expressed in this list, comparing the two sides shows that all its coefficients are fixed by the power $[k-t]$, since the transformed list is still independent. The fixed field has order $p^{g_t}$. There are at most $e$ elements in the list. This proves the bound even if $A$ is singular. A translate of a direction therefore contains at most $p^s$ points of any $W_c$.

## Covering without common scalars

If $n\le s$, use the entire projective line as the blocking set. Its largest intersection is $p^{ne}+1$.

Fix $t$ and let $D_{\lambda,t}(x,y)=(\lambda x,\lambda^{[t]} y)$ for $\lambda\in K^\times$. This map fixes each $U_{A,t}$ setwise, and

```math
 D_{\lambda,t}^{-1}W_1=W_{\lambda^{[k]}/\lambda^{[t]}} .
```

Suppose henceforth that $n>s$. Take one representative of each one-dimensional prime-field subspace of an $(s+1)$-dimensional prime-field subspace $D\subset K$. For each $t$ include all $R_s$ corresponding inverse images of $W_1$. For a line $z+U_{A,t}$, write $U=U_{A,t}$. The quotient $V/(W_1+U)$ has dimension $\dim_{\mathbb F_p}(W_1\cap U)\le s$ by the dimension formula. The map

```math
 D\longrightarrow V/(W_1+U),\qquad
 \lambda\longmapsto D_{\lambda,t} z+(W_1+U)
```

is prime-field linear, with the zero map on $V$ understood at $\lambda=0$. Its kernel contains one of the representatives. For that representative $D_{\lambda,t}z+U$ meets $W_1$, giving the desired intersection after applying the inverse. Every vertical line already meets each graph. The upper bound follows by summation over all $mR_s$ graphs.

Finally include the vertical point at infinity. This hits the remaining line and adds at most one to any count.

## Unbounded dimension over the kernel

Use [Dover's description of André planes, Section 2](https://doi.org/10.61091/jcmcc120-039), take $e=1$, $n=dh$ with $h\ge 2$, and $p^d>2$. Write $N$ for the norm from $K$ to $\mathbb F_{p^d}$. Besides the axes take all graphs

```math
 y=a x^{[t(N(a))]},\qquad a\in K^\times,
 \qquad t:\mathbb F_{p^d}^\times\longrightarrow d\mathbb Z/n\mathbb Z .
```

Indeed a collision at a nonzero input forces equal norms of the coefficients, then equal twists and equal coefficients. Counting now gives a spread. The theorem applies whenever the number of distinct twists is at most $m$, with no dependence on $d$ or $h$. Both degrees can grow.

Take $t(1)=0$ and $t(z)=d$ for every other norm. Any additive endomorphism preserving every direction acts coordinatewise by the axes, with identical component maps by the slope one. The component commutes with multiplication by every norm-one element. These generate $K$ as a prime-field algebra since their number $(p^n-1)/(p^d-1)$ exceeds the size of the multiplicative group of every proper subfield, at most $p^{n/2}-1$. The component therefore commutes with every multiplication, so is itself multiplication by a scalar. A direction of twist $d$ forces this scalar to lie in $\mathbb F_{p^d}$. Conversely all these scalars work. Thus no larger scalar field can make all members of this spread linear, and their dimension over the kernel is $h$, arbitrarily large with only two twists.

The absolute bound for unrestricted planes remains open. The theorem needs the specified semilinear coordinates and gives no uniform estimate in growing characteristic. See the [finite checks](README.md#checks-for-the-semilinear-and-andré-notes) for an example over $\mathbb F_8$.
