# Root counts for two products at successive exponent scales

[Issue 2458](https://github.com/1337isnot1337/solved-conjectures/issues/2458) · [ProofAtlas 238](https://www.proofatlas.ai/open-problems/#problem-koiran-real-tau-conjecture) · [Source and scope audit](AUDIT.md) · [Exact tests](check.py) · [Superlinear lower bound](LOWER.md) · [Comparable gaps](COMPARABLE.md)

**Research result, 14 December 2026.** Koiran's real τ-conjecture remains open. The theorem below permits arbitrarily many different binomials, arbitrary multiplicities and unbounded degree ratios. It restricts the scales of the binomials and has two summands.

In particular, if all normalized binomials are $`x^d+a`$ with $a>0$ and each distinct gap $d$ divides the next, a nonzero difference of two products with $p\ge1$ such factors in total has at most $2p$ positive roots. Constants and monomials are free. For instance the gaps can be $2,4,8,\ldots,2^p$, where expansion can give exponentially many monomials. The bound $2p$ is sharp for every $p$ when powers are allowed, even for the gaps $2,32,512,\ldots$. An arbitrary polynomial in the largest power can also be included on each side at a cost measured by its distinct roots. This last feature lets us treat both signs on dyadic scales.

With no restriction on gaps, [two products of unit binomials](LOWER.md) can already give order at least $k\log k$ positive roots with $k$ factors per product. This rules out a general linear bound even when both products have only zero and one as coefficients. For a fixed cap on the largest-to-smallest gap ratio, the [comparable-gap theorem](COMPARABLE.md) gives a quadratic upper bound even with both signs and arbitrary powers of unit binomials.

## Theorem

Consider a nonzero difference $F=A-B$. Each side is a nonzero real constant times a monomial, a nonzero real polynomial in $z=x^D$, and a product of positive integer powers of factors

```math
x^{d_i}+a_i,\qquad a_i>0,\qquad 1\le d_i\le D.
```

All exponents are integers. Write $P,Q$ for the two polynomials in $z$, and $q$ for the number of distinct nonzero complex roots of $PQ$. Count $p$ binomial bases across both sides, counting a powered base once. List the distinct $d_i$ in increasing order and append $D$ if absent. At each consecutive pair $d<e$, let $h$ be the number of bases so far (those with gap at most $d$). Require at least one of

```math
 e/d\text{ is an integer},\qquad e/d\ge 2h-1.
```

Then the number of distinct positive roots is at most

```math
 \max(1,2p)+3q.
```

The first jump from a single base is unrestricted. For even gaps the same theorem applies to $F(-x)$, with $P,Q$ changed by reflection if needed.

## A transfer identity

On moving from $w=x^d$ to $z=x^e$, put $\alpha=d/e$. A single fraction $w/(w+a)$ turns into a positive mixture of the same kind of fraction at the new scale. For $z,a>0$ and $0<\alpha<1$,

```math
 \frac{z^\alpha}{z^\alpha+a}
 = \int_0^\infty \frac{z}{z+u} L_\alpha(u,a)\,du,
 \qquad
 L_\alpha(u,a)=
 \frac{\sin(\pi\alpha)}{\pi}
 \frac{a u^{\alpha-1}}{u^{2\alpha}+2a u^\alpha\cos(\pi\alpha)+a^2}.
```

Indeed, apply Cauchy's integral formula to the principal branch of
$\zeta^{\alpha-1}/(\zeta^\alpha+a)$ on a slit annulus about the negative real axis. There are no poles off the slit. The two circular contributions vanish as the inner radius tends to zero and the outer radius tends to infinity, by the bounds $O(|\zeta|^{\alpha-1})$ and $O(|\zeta|^{-1})$ on the function. Its upper boundary imaginary part at $-u$ is $-\pi L_\alpha(u,a)$, and the lower value is the conjugate. Multiply the resulting integral by $z$. Monotone convergence as $z$ tends to infinity gives total mass one.

For increasing positive arguments, all minors of $L_\alpha$ up to order $n\ge2$ are nonnegative if $1/\alpha$ is an integer or $1/\alpha\ge n$. This is exactly [Simon, Corollary 1](https://arxiv.org/pdf/1412.0132#page=3), with the first variable replaced by $u^\alpha$ and positive row and column factors. Order one holds for all $\alpha$.

## Counting variations

Take a finite list of real weights at distinct positive sites, arranged in increasing order. Drop zeros. If it has $r$ sign changes and the kernel has nonnegative minors through order $r+1$, the density

```math
 g(u)=\sum_j b_j L_\alpha(u,a_j)
```

has at most $r$ sign changes, meaning that no $r+2$ increasing samples have alternating nonzero signs.

Here is a proof covering weak minors. Group the sites into $r+1$ consecutive runs of like sign. Form a column per run by adding its kernel columns with weights $|b_j|$. Every ordered maximal minor is nonnegative by multilinearity. The run columns are linearly independent as functions. Indeed the original columns, after removing the common row factor and writing $v=u^\alpha$, are rational functions with disjoint pole pairs $-a_j e^{\pm i\pi\alpha}$. Hence some maximal minor is nonzero. Among any proposed alternating samples, one can perturb the first $r+1$ slightly to make their determinant nonzero by real analyticity, preserving order and signs. The alternating vector of maximal cofactors of the sampled matrix annihilates its columns. Its dot product with the alternating samples of $g$ is nonzero since all nonzero contributions have the same sign. This is impossible.

Consequently, at scale $z=x^D$, any linear combination

```math
 H(z)=\sum_{i=1}^p c_i\frac{z^{d_i/D}}{z^{d_i/D}+a_i}
```

is a locally uniform limit on the slit plane $\Omega=\mathbb C\setminus(-\infty,0]$ of finite sums of $z/(z+u)$ whose ordered weights have at most $2p-2$ sign changes when $p\ge1$.

To see this, start with the atoms at the first gap. At each jump apply the identity to the current finite sum. The density has no more changes than the input since $r+1\le 2h-1$. Approximate the integral by finite sums with that same bound on variations. Truncate both tails and use ordered Riemann samples with positive mesh lengths. This works uniformly on each compact subset of $\Omega$ since $z/(z+u)$ is uniformly bounded there for all $u>0$, and the density is absolutely integrable. The transfer identity extends to $\Omega$ by analyticity. Insert the new atoms at this gap. Each insertion adds at most two changes, and combining coincident weights cannot increase the count. An empty input contributes zero. The initial $h$ atoms have at most $h-1$ changes. Thus the stated budget holds by induction. For the limiting step, the power map $z\mapsto z^\alpha$ sends compact sets into compact subsets of $\Omega$. Approximate first on that image, then perform the finite transfer with arbitrarily small additional error. Exhausting $\Omega$ proves the assertion.

## A rational term at the final scale

Let $R$ be real rational and bounded at infinity, with only simple poles. Let $T$ be its reduced real denominator, of degree $b$, and let $b_-$ count its negative roots. Suppose

```math
 G(z)=R(z)+\sum_{j=1}^M b_j\frac z{z+u_j}
```

is not identically zero, with distinct ordered positive sites and $r$ sign changes among the nonzero weights. Then $TG$ has at most $b+b_-+r+1$ zeros in $\Omega$, counted with multiplicity.

Indeed, $TG$ is a polynomial of degree at most $b$ plus simple fractions with residues $-b_j u_j T(-u_j)$. The nonzero residues have at most $r+b_-$ changes. Delete zero residues. If $m$ poles remain, clearing them gives degree at most $m+b$. Between any two consecutive poles with like residues the real function $TG$ goes to opposite infinities, giving a negative zero. At least $m-1-r-b_-$ zeros can thus be deducted from the degree bound, which proves the claim even when this deduction is vacuous.

The same bound holds for a locally uniform limit after multiplication by $T$, provided the limit is not identically zero. Indeed any finite collection of its zeros can be surrounded by disjoint closed disks in $\Omega$ with zero-free boundaries. Rouché's theorem preserves the count inside for all sufficiently good approximations.

## Proof of the theorem

On the positive line off the zeros of $AB$, take

```math
 x\frac{d}{dx}\log |A/B|
 =R(z)+H(z),\qquad
 R(z)=c+Dz\left(\frac{P'(z)}{P(z)}-\frac{Q'(z)}{Q(z)}\right),
 \qquad z=x^D.
```

Here $c$ is the difference of monomial exponents. Each powered binomial contributes one term of $H$ with coefficient its signed multiplicity times $d_i$. The distinct nonzero roots of $PQ$ give all possible poles of $R$, each at most simple. Let $q_+,q_-$ count respectively the positive and negative roots of $PQ$ without multiplicity. We have $b\le q$ and $b_-\le q_-$.

If the logarithmic derivative vanishes identically, $A/B$ is constant on some interval, hence constant as a rational function. Since $F$ is nonzero its only possible positive roots are common roots of the sides, at most $q_+$. Otherwise, when $p\ge1$, the previous two sections bound the number of zeros of the logarithmic derivative away from the exceptional points by

```math
 q+q_-+2p-1.
```

On each of the $q_++1$ complementary intervals, every zero of $F$ is a zero of $\log |A/B|$. Rolle's theorem costs at most one extra zero per interval. Allow a further $q_+$ for the exceptional points themselves. The total is at most $2p+q+q_-+2q_+\le 2p+3q$. When $p=0$, the nonzero logarithmic derivative has numerator of degree at most $q$, giving $1+3q$ by the same argument.

## Sharpness with powered bases

For every $p\ge1$ there are exactly $2p$ distinct positive roots with $p$ powered binomial bases and $q=0$. Set $s_j=16^{j-1}$, $m_1=1$ and $m_j=2s_j$ for $j\ge2$. Consider the even function

```math
 U(t)=-\log 2+\sum_{j=1}^p (-1)^{j-1}m_j\log\cosh(t/s_j).
```

It starts negative. At $t=4s_i$ replace each $\log\cosh(t/s_j)$ for $j\le i$ by $t/s_j$ and set the later terms to zero. The signed sum, excluding the constant, becomes $(-1)^{i-1}4s_i$ since the successive slopes are $1,-2,2,-2,\ldots$. For $v\ge0$ we have $v-\log 2\le\log\cosh v\le v$ and $\log\cosh v\le v^2/2$ (integrate $\tanh v\le v$). Thus the total error including the constant is bounded by

```math
 \left(1+\sum_{j\le i}m_j\right)\log 2+
 16s_i^2\sum_{j>i}\frac1{s_j}
 \le \left(\frac{32\log 2}{15}+\frac{16}{15}\right)s_i
 <4s_i.
```

So the signs alternate, giving $p$ positive zeros in $t$ and their reflections. Put $x=\exp(t/s_p)$ and $d_j=s_p/s_j$. The equation $\exp U(t)=1$ uses

```math
 \cosh(t/s_j)=\frac{x^{2d_j}+1}{2x^{d_j}}.
```

Clearing the positive denominators gives exactly two products with rational coefficients and gaps forming a divisibility chain. The signs at the test points ensure the difference is nonzero. The upper bound proves exactness. This construction uses large multiplicities, so it establishes sharpness in the number of powered bases, without providing a superpolynomial lower bound in Koiran's size measure.

## Both signs on a dyadic ladder

Suppose the $N$ binomial bases have gaps in $d,2d,\ldots,2^L d$ (powers of two times a fixed positive integer $d$). Coefficients of either sign are allowed on either side. After removing constants and monomials, each base has the form $x^e+a$ or $x^e-a$ with $a>0$. Set $D=2^L d$. For $e=2^j d$ use

```math
 (x^e-a)\prod_{s=0}^{L-j-1}\left(x^{2^s e}+a^{2^s}\right)
 =x^D-a^{2^{L-j}}.
```

Apply the identity to the full power of each such base, clearing the positive factors on both sides. This preserves positive roots exactly. If $B$ bases had a minus sign, then $q\le B$ and $p\le N-B+LB$. The positive root count is at most $1+(2L+3)N$. Apply this separately to $F(-x)$ and allow the origin. The resulting real bound is

```math
 3+(4L+6)N.
```

For example $L\le N$ gives a quadratic bound with no restriction on the common scale, coefficients or multiplicities. Arbitrarily long missing stretches of dyadic scales cost their length in this argument. The all-positive divisibility result has no such cost.

## Where the general argument stops

The transfer identity still holds for an arbitrary ratio. Simon's characterization says that when $e/d$ is nonintegral and smaller than the order needed, total positivity at that order fails. This does not imply that the structured input measures actually attain the bad minors. For three or more products, taking a logarithmic derivative of a ratio of two products no longer converts the whole zero equation into a linear combination of individual contributions. Neither obstruction is a counterexample.
