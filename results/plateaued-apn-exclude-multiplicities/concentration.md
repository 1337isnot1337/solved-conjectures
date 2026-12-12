# Two levels for almost all exclude multiplicities of quadratic APN maps

## Statement

Let $`F:V\to Y`$ be quadratic and APN between binary spaces of dimension $`2m`$. Write $`Q=2^{2m}`$, $`T=(Q-1)/3`$. We use the [mask notation and hyperplane formula](extremes.md) for the number $`\mu_t`$ of triples of distinct graph points summing to $`(x,F(x)+t)`$, for $`0\ne t\in Y`$. For nonzero $`v\in Y^\vee`$ put

```math
A_v(a,b)=v(F(a+b)+F(a)+F(b)+F(0)),\qquad
k_v=\dim\ker A_v,\qquad
w_v=(2^{k_v}-1)/3.
```

These are indeed the weights of the companion note. Group the square of a Walsh coefficient by the difference of the two inputs. Only differences from $`\ker A_v`$ survive the inner sum, and their signs form a character there. Thus every squared coefficient is zero or $`Q2^{k_v}`$. Put $`w_0=0`$. Choose any $`v_*`$ of largest weight and write $`w_*=w_{v_*}`$.

**Theorem.** There are positive absolute constants $`c,\eta`$ such that the following hold for all sufficiently large $`m`$, uniformly over $`F`$.

1. Except for at most $`Q^{1/2-c}`$ offsets $`t`$,

```math
\left|\mu_t-\frac{T+(-1)^{v_*(t)}w_*}{2}\right|
\le Q^{1-c}.
```

In particular $`\mu_t\ge Q/8-O(Q^{1-c})`$ there.

2. All offsets with $`\mu_t\le\eta Q`$ lie in a single linear subspace of $`Y`$ of dimension at most $`(1-c)m`$. In particular, if the invertible linear maps preserving multiplicities have no common invariant subspace of dimension between 1 and $`(1-c)m`$, then every offset has multiplicity greater than $`\eta Q`$.

The first assertion controls both tails around prescribed levels. The second places the small offsets in one subspace, a conclusion stronger than just a bound on their number. The two exceptional sets need not coincide. These are partial results for [Mihaila–Thornburgh 8.2](https://arxiv.org/pdf/2509.02280v3#page=27). They leave open the minimum for general maps inside the exceptional subspace.

## A weight with the largest atom removed

The radicals of distinct nonzero masks meet only at zero, since $`B(a,b)=F(a+b)+F(a)+F(b)+F(0)`$ maps $`b`$ onto a hyperplane when $`a\ne0`$. In fact the nonzero radicals partition the nonzero directions after zero is removed. In particular $`\sum_v w_v=T`$. No $`A_v`$ for $`v\ne0`$ can be zero. Otherwise every other nonzero mask would be bent, giving a space of $`2m-1`$ masks with all its nonzero masks bent, impossible for $`m\ge2`$ by [Mihaila–Thornburgh, Lemma 4.12](https://arxiv.org/pdf/2509.02280v3#page=13). Thus

```math
k_{v_*}\le 2m-2,\quad
w_*\le (Q/4-1)/3,\quad
k_v\le m\quad (v\ne0,v_*).
```

The last bound follows by disjointness of the two largest radicals. Define $`p(v)=w_v/T`$ except that $`p(v_*)=0`$. The mass of $`p`$ is at most one and at least $`3/4`$.

We use the [large-radical matrix lemma](https://github.com/1337isnot1337/solved-conjectures/blob/7a883c68a7fb9390050fe46c97979f672f7fc181/research/quadratic-apn-mask-bound/MATRICES.md) from [#1761](https://github.com/1337isnot1337/solved-conjectures/issues/1761). In a linear family of alternating forms on $`2m`$ variables, an affine space of indices of dimension $`m+o(m)`$ cannot have $`2^{m-o(m)}`$ indices with nullities $`m+o(m)`$ and pairwise disjoint radicals. Here and below disjoint subspaces means trivial intersection. The assertion is about sequences as $`m\to\infty`$, with the error terms uniform on each selected set. The lemma uses the collision estimate from the work on [#1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7649414334) and the trilinear case of [Chen–Ye, version 1, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2).

## Fourth moment

For $`f:Y^\vee\to\mathbb R`$, put $`\widehat f(t)=\sum_v f(v)(-1)^{v(t)}`$ and use normalized expectation on $`Y`$. Write

```math
\mathcal E(f)=\mathbb E_t |\widehat f(t)|^4
=\sum_{a+b=c+d} f(a)f(b)f(c)f(d).
```

We claim that some absolute $`\delta>0`$ gives

```math
\mathcal E(p)\le 2^{-(1+\delta)m}.
```

Otherwise take a sequence with energy at least $`2^{-m-o(m)}`$. Split the positive weights of $`p`$ by their at most $`m`$ nullities. By the triangle inequality for the fourth norm of their Fourier transforms, some single part $`f=\alpha 1_S`$ still has energy at least $`2^{-m-o(m)}`$. It has common nullity $`k\le m`$ and $`\alpha=(2^k-1)/(Q-1)`$. The trivial bound counting three freely chosen indices gives

```math
2^{-m-o(m)}\le\mathcal E(f)
\le \alpha^4 |S|^3
\le\alpha
\le 2^{-m}.
```

Hence $`k=m-o(m)`$, $`|S|=2^{m+o(m)}`$ and $`\mathcal E(1_S)\ge 2^{-o(m)}|S|^3`$. Indeed the mass $`\alpha |S|`$ is at most one and the chain forces it to be at least $`2^{-o(m)}`$.

By the polynomial Balog–Szemerédi–Gowers theorem ([Reiher–Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245#page=2), with $`\varepsilon=1/4`$), some subset $`S'\subset S`$ has size at least $`2^{m-o(m)}`$ and doubling at most $`2^{o(m)}`$. In characteristic two the sumset and difference set agree. By [Gowers–Green–Manners–Tao, Theorem 1.2](https://arxiv.org/pdf/2311.05762#page=2), $`S'`$ is covered by $`2^{o(m)}`$ cosets of one subspace of size at most $`|S'|`$. One such coset contains at least $`2^{m-o(m)}`$ elements of $`S`$, so its dimension is $`m+o(m)`$. This contradicts the matrix lemma and proves the claim.

For $`0\ne t\in Y`$ the hyperplane formula reads

```math
2\mu_t=T+(-1)^{v_*(t)}w_*+T\widehat p(t).
```

The lower of the two centers is at least $`Q/8`$. There are at most $`2^{(1-\delta/2)m}`$ values of $`t`$ with $`|\widehat p(t)|>2^{-\delta m/8}`$, by the fourth moment. This proves the first assertion, reducing $`c`$ as needed.

## Where the small offsets can lie

A consequence of the same energy estimate is the following bound on every affine subspace $`A\subset Y^\vee`$,

```math
p(A)^4\le |A|\mathcal E(p).
```

Indeed, sums of two points of $`A`$ lie in its direction space. Group pairs in $`A^2`$ by their sum, apply Cauchy–Schwarz and use the nonnegativity of $`p`$ to bound the sum of squares by the full energy.

Take $`0\lt\delta\lt1`$ in the preceding estimate and put $`d=\lceil(1-\delta/4)m\rceil`$. Suppose that $`t_1,\ldots,t_d`$ are independent and $`\mu_{t_i}\le\eta Q`$. For each $`i`$ we have

```math
\sum_{v:v(t_i)=0}p(v)\le\mu_{t_i}/T\le4\eta.
```

Choose $`0\lt\theta\lt1/2`$ with binary entropy $`H_2(\theta)\lt\delta/8`$ and then take $`\eta=\theta/16`$. Masks vanishing on more than $`\theta d`$ of the $`t_i`$ have total mass at most $`4\eta/\theta=1/4`$ by summing the preceding inequalities. At least $`1/2`$ of mass therefore lies on the masks vanishing on at most $`\theta d`$ of them.

Those masks are a union of at most $`2^{d H_2(\theta)}`$ fibers of $`v\mapsto(v(t_i))_{i=1}^d`$, by the binary binomial tail bound. Each fiber has size $`2^{2m-d}`$. The affine subspace estimate gives each of them mass at most

```math
\left(2^{2m-d-(1+\delta)m}\right)^{1/4}
\le 2^{-3\delta m/16}.
```

The total tends to zero, a contradiction. Thus the small offsets span dimension less than $`d`$. Their span is invariant under every linear multiplicity symmetry. This proves the second assertion. For example $`c=\delta/16`$ works in both conclusions.

The [finite check](check.py) verifies the hyperplane and fourth-moment identities on two binary cube maps. The estimates for growing dimension are entirely in the written proof.
