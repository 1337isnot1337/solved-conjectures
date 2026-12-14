# Extending the construction across an arbitrary cocircuit

**Partial theorem for Stanley’s conjecture.** Let $`M`$ be a finite matroid of rank $`r=a+1`$, with $`a\ge2`$. Write $`F`$ for a hyperplane and $`P=M|F`$. Put $`K=\lfloor(a+2)^2/4\rfloor`$. Either condition below suffices for $`H_M`$ to be the degree polynomial of a pure monomial order ideal.

1. The cogirth of $`P`$ is at least $`4a^4 K^a`$.
2. There exists a nonempty $`S\subseteq F`$ with $`K|H\cap S|\lt |S|`$ for every hyperplane $`H`$ of $`P`$.

In particular, **any uniform restriction of rank one below full rank, with more than $`K(a-1)`$ elements, suffices**. Take its closure for $`F`$. In condition 1 the cogirth is measured *inside* $`F`$. There is no lower bound on the size of the complementary cocircuit or on any other cocircuit of $`M`$. For instance, one can add two elements outside $`F`$, even two parallel elements. In that case the first differences of $`H_M`$ itself need not be nonnegative. The general [1977 conjecture](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) remains open.

We use the notation of the [small-flat and large-cogirth theorem](cogirth.md). See also the [source record](cogirth-sources.md) and [finite checks](check_hyperplane.py).

## A fixed exponent

For a matroid $`N`$ of rank $`q\le b`$ put

```math
 D_b(N;t)=(1-t)^{b+1}\sum_{I\text{ independent in }N}
             \left(\frac{t}{1-t}\right)^{|I|}
          =(1-t)^{b+1-q}H_N(t).
```

Use only its coefficients in degrees $`0,\ldots,q`$, denoted by $`d_i(b,N)`$. The exponent $`b+1`$ will stay fixed when contracting an outside element.

**Lemma.** Suppose $`0\le q\le b\le a`$. The numbers $`d_i(b,N)`$ through $`q`$ form an O-sequence if $`N`$ has cogirth at least $`4a^4K^a`$, or if a set $`S`$ of size greater than $`K`$ satisfies $`K|S\cap H|\lt |S|`$ for every hyperplane of $`N`$. The rank-zero conclusion is automatic.

Here are the details of the extension of the [algebraic estimate](cogirth.md#the-local-algebraic-estimate). For $`q\ge1`$, use the same face ring and the forms $`L_0,\ldots,L_b`$. Degrees through $`q`$ are the only ones needed. In the version using $`S`$ include any loops among the evaluation points, even though their variables vanish. The first $`q`$ forms are parameters. For each $`q\le l\le b+1`$ write $`B_l`$ for the quotient by the first $`l`$ forms. We claim

```math
 \dim (B_l)_s=[t^s](1-t)^{l-q}H_N(t)
```

on an initial range of $`s`$, specified below. This holds in all degrees for $`l=q`$. In passing to $`l\gt q`$, the right side is a lower bound from the preceding equality in degrees $`s,s-1`$, by quotienting by one more linear form. The constant term is always one. For the upper bound in degree $`1\le s\le q`$ take $`d=l+1-s`$ exterior vectors. The squarefree map of (3) there uses exponents at most $`d-1+s-1=l-1`$. When the exterior complex is exact in positive positions the upper bound from (5) there is

```math
 \sum_{j=0}^s(-1)^j\binom{d-1+j}j f_{s-j}(N)
 = [t^s](1-t)^{l-q}H_N(t).
```

This proves the claim by induction on $`l`$ whenever these complexes are exact for the indicated degrees. Note $`sd\le s(a+2-s)\le K`$.

In the case of $`S`$, each lost coordinate lies in a proper flat of $`N`$, possibly the flat of loops. Its intersection with $`S`$ has size less than $`|S|/K`$. Also $`|S|\gt K\ge d`$. The [weighted perturbation argument](cogirth.md#a-restriction-suffices) gives exactness for all these degrees, using the Fourier vectors on $`S`$ and the same sufficiently small nonzero weight off $`S`$ throughout. Thus the coefficients are realized by standard monomials through $`q`$.

In the case of large cogirth delete the loops of $`N`$ and let $`n`$ be the remaining size. The estimate with all $`n`$ columns works whenever the largest nullity of a rank-$`(s-1)`$ flat is less than $`n/K`$. These degrees form an initial range. For all subsequent transitions $`j\to j+1\le q`$ apply [the large-flat comparison](cogirth.md#large-flats-and-compression) with $`d_i(b,N)`$ in place of $`g_i`$. In (6) the successive ratios are bounded by $`(b+2-i+u)(i-u)/((u+1)c)\le a^2/c`$ at term $`u`$, where $`c`$ is the cogirth of $`N`$. In (7) a rank-$`j`$ flat of size at least $`n/K`$ gives the same saving $`K^{-a}/a^2`$ since $`j+1\le a`$. Thus (8) gives the same inclusion of colex layers. This proves the lemma in the large-cogirth case.

## Nested order ideals on the hyperplane

Write $`E`$ for the complement of $`F`$ and $`k=|E|`$. If $`k=1`$ the remaining element is a coloop, and the result follows from the lemma with $`b=q=a`$ by [adding one variable](cogirth.md). Hence suppose $`k\ge2`$. For each independent $`J\subseteq E`$ let

```math
 P_J=(M/J)|F,\qquad q_J=\mathop{\mathrm{rk}} P_J.
```

Then $`q_\varnothing=a`$, and $`q_J=a+1-|J|`$ for nonempty $`J`$, since adjoining any outside element to $`F`$ gives full rank.

Every proper flat of $`P_J`$ lies in a hyperplane of $`P`$. Indeed an $`F`$-subset spanning $`P`$ spans $`P_J`$, and an $`F`$-element in its original closure is still in its closure after contraction. The same holds after contracting elements of $`F`$ if we retain them as loops. Hence the cogirth cannot decrease, and in condition 2 the same $`S`$ works, including any contracted elements as loops. Here $`|S|\gt K`$ since $`a\ge2`$ and $`S`$ spans $`P`$. Moreover even when the remaining rank is one, fewer than $`|S|/K`$ elements of $`S`$ are loops, so it contains at least $`K`$ nonloops.

Replace the coefficient sequence $`d_i(a,P_J)`$ through $`q_J`$ by its compressed monomial order ideal $`U_J`$ in colex order. These ideals exist by the lemma and Macaulay compression. We claim that

```math
 J\subseteq J'\quad\Longrightarrow\quad U_{J'}\subseteq U_J.
 \tag{1}
```

It suffices to add a single $`e`$. For $`J=\varnothing`$, every singleton gives the identical matroid on $`F`$. Otherwise the independent $`I\subseteq F`$ in $`P_J`$ lost on adding $`e`$ are exactly those for which $`I+e`$ has a circuit in $`M/J`$. There is a unique such circuit $`W+e`$, where $`W\subseteq I`$ is nonempty. Conversely for each such circuit choose $`I=W\cup T`$ with $`T`$ independent in $`P_J/W`$. Thus

```math
 D_a(P_J;t)-D_a(P_{J+e};t)=
   \sum_{W+e\ \text{circuit}}t^{|W|} D_{a-|W|}(P_J/W;t),
```

where the circuits in the sum use only $`F\cup\{e\}`$. In degrees $`i\le q_{J+e}=q_J-1`$ each contributing index $`i-|W|`$ is within the rank $`q_J-|W|`$ of the corresponding contraction. Nonnegativity by the lemma proves (1). The argument would fail with an exponent adjusted to the rank at every step. For instance a free truncation can increase the ordinary first differences.

## The remaining variables

Use $`k`$ new variables $`y_1,\ldots,y_k`$. For each $`v\in U_\varnothing`$ of degree $`i`$ put

```math
 L=r-i,\qquad
 \mathcal D_v=\{J\subseteq E:\ J\text{ independent},\ v\in U_J\}.
```

By (1) this is a simplicial complex containing all $`k`$ singletons. Every face has size at most $`L`$. If $`v'`$ is a proper divisor of $`v`$ then $`\mathcal D_v\subseteq\mathcal D_{v'}`$ and $`L' \gt L`$.

We need the following polynomial for the monomials attached to $`v`$. Brackets with subscript $`\le L`$ truncate to degree $`L`$.

```math
 W_v(t)=
 \left[\sum_{J\in\mathcal D_v}\left(\frac{t}{1-t}\right)^{|J|}\right]_{\le L}
    -t^L.
 \tag{2}
```

Indeed splitting independent sets according to their part in $`E`$ gives

```math
 H_M(t)=(1-t)H_P(t)+\sum_{\varnothing\ne J\subseteq E,\ J\text{ independent}}
               t^{|J|} H_{P_J}(t).
```

For $`J\ne\varnothing`$ we have $`D_a(P_J;t)=(1-t)^{|J|}H_{P_J}(t)`$. Truncating after degree $`r`$ in the preceding sum uses precisely the coefficients through $`q_J`$ of this numerator before dividing by $`(1-t)^{|J|}`$. For the empty set, $`(1-t)H_P(t)`$ contributes the counts of $`U_\varnothing`$ and a final coefficient $`-h_a(P)=-|U_\varnothing|`$ in degree $`r`$. This explains the subtraction in (2) and shows

```math
 H_M(t)=\sum_{v\in U_\varnothing} t^{\deg v} W_v(t).
 \tag{3}
```

### Recovering purity after the subtraction

Compress the faces of each $`\mathcal D_v`$ to the first sets of the same size in colex order on $`\{1,\ldots,k\}`$. By [Kruskal–Katona](https://escholarship.org/content/qt03k1h0m5/qt03k1h0m5_noSplash_66797a19cee340992e402426f40b9f77.pdf#page=24) this gives another simplicial complex, and the compressed complexes still nest. They have the same polynomials (2).

If the compressed complex contains an edge, it contains $`\{1,2\}`$. Use all monomials up to degree $`L`$ supported on its faces and remove just $`y_2^L`$. The monomials of exact support $`J`$ have generating function $`(t/(1-t))^{|J|}`$ before truncation. This realizes (2) and leaves purity intact. A pure power of $`y_2`$ below degree $`L`$ can extend using $`y_1`$, and every other nonconstant monomial can extend by one of its own variables.

If there is no edge, use the divisors of

```math
 y_1^{L-1}y_2,\quad y_3^L,\ldots,y_k^L.
```

This includes $`L=1`$ and $`k=2`$. There are $`k`$ monomials in each positive degree below $`L`$ and $`k-1`$ in degree $`L`$, again exactly (2).

In both cases denote the resulting pure ideal by $`V_v`$. For any proper divisor $`v'`$ the inclusion $`V_v\subseteq V_{v'}`$ holds. When both compressed complexes have edges the removed pure power for $`v'`$ has strictly larger degree. When neither does, each displayed generator divides its longer counterpart. In the mixed case the larger complex has the edge $`\{1,2\}`$, and once more its removed power has larger degree.

Consequently the set of all $`vw`$ with $`v\in U_\varnothing`$ and $`w\in V_v`$ is closed under both kinds of division. Each member extends within its own fibre to degree $`r`$. By (3) this pure ideal has degree polynomial $`H_M`$, as claimed.
