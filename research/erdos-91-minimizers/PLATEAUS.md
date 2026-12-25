# Counting similarity classes near the end of a plateau

Write $`f(n)`$ for the minimum number of positive distances determined by $`n`$ points in the plane. Let $`A(n)`$ be the number of similarity classes of minimizers. For fixed $`0<\epsilon<1/2`$ and all sufficiently large $`N`$, if

```math
1\le s\le N^{1/2-\epsilon},\qquad n=N-s,\qquad f(n)=f(N),
```

then for an absolute constant $`c>0`$ we have

```math
A(n)\ge \frac{c}{\sqrt N}\binom Ns.
```

In particular, at every sufficiently large size immediately followed by another size with the same minimum, there are at least $`c\sqrt{n+1}`$ classes. If some minimizing $`N`$-point set is similar to a subset of the triangular lattice, the bound improves to $`\binom Ns/12`$ throughout this range.

The deletion argument in https://www.erdosproblems.com/forum/thread/91 bounds the number of copies of an $`n`$-subset by counting images of a pair of points. Here we count isometries that take almost all of the ambient set back into that set. The earlier reduction to strict increases can also be found at https://github.com/lefttosolve2/open-math-agents/pull/181743. These estimates count classes away from strict increases. They leave that case of https://www.erdosproblems.com/91 open.

## Two bounds for a set with few orbits

Use $`D(P)`$ for the number of positive distances in a finite planar set $`P`$. We give details because the number of orbits may grow with the set.

**Translations.** Suppose $`N`$ points are covered by $`u`$ strings of consecutive iterates of one nonzero translation, each string having at most $`N`$ points. Then

```math
D(P)\ge N/4-1-O(u^2 N^{o(1)}).
```

After a similarity, a chosen point of $`P`$ is the origin and the translation adds $`(1,0)`$. Group the points according to their absolute height and their horizontal coordinate modulo one up to sign. Each string belongs to one group. In each group a fixed squared norm occurs at most four times. We compare the sets of squared norms from different groups, counting zero for now.

Two strings give lists of the form

```math
(i+a)^2+y^2,\qquad (j+b)^2+z^2,\qquad 0\le i,j\lt N
```

with integer indices in the respective strings. For equal absolute heights, even one coincidence forces the same group. For unequal absolute heights, the pairs of indices giving coincidences lie on

```math
i^2-j^2+2ai-2bj+C=0,\qquad C=a^2-b^2+y^2-z^2 .
```

This hyperbola contains no line since $`z^2-y^2\ne0`$. If there are at least three solutions, three of them are noncollinear, and their equations determine $`2a,-2b,C`$ by a nonsingular integer matrix with rows $`(i,j,1)`$. Cramer's rule gives a common denominator and numerators bounded by fixed powers of $`N`$. Taking $`q`$ twice the absolute determinant, we have integers $`qa,qb`$, and

```math
\big(q(i+a)-q(j+b)\big)\big(q(i+a)+q(j+b)\big)=q^2(z^2-y^2)
```

is a nonzero integer of magnitude $`N^{O(1)}`$, as is seen using any one solution. Each ordered factorization determines the indices. The elementary divisor bound thus gives $`N^{o(1)}`$ coincidences uniformly. For completeness, for any fixed $`\delta>0`$ the bound $`\prod_{p^e\parallel m}(e+1)=O_\delta(m^\delta)`$ follows from $`e+1\le 2^e\le p^{\delta e}`$ for large primes, absorbing the bounded suprema of $`(e+1)p^{-\delta e}`$ for the finitely many smaller primes. Summing the intersection bounds over pairs of strings from different groups and removing zero proves the claim.

**Rotations.** Let $`\Gamma`$ be a subgroup of the unit circle of multiplicative rank at most one, including finite groups. Suppose $`P`$ consists of $`M`$ nonzero complex points covered by $`u`$ orbits $`z\Gamma`$. Then for some absolute $`C`$,

```math
D(P)\ge M/2-1-Cu^2 .
```

Choose a point of $`P`$ as the pin and rotate the plane about zero so that this point is a positive real number $`w`$. On each circle of radius $`r>0`$, a fixed distance to $`w`$ occurs at most twice. For orbits $`ra\Gamma`$ and $`sb\Gamma`$ of distinct radii, with $`|a|=|b|=1`$, a common distance requires

```math
wr a x + wr\bar a x^{-1} -ws b y-ws\bar b y^{-1}=r^2-s^2,
\qquad x,y\in\Gamma .
```

After dividing by the nonzero right side, apply Theorem 1.1 of Evertse, Schlickewei and Schmidt, https://arxiv.org/abs/math/0409604. The vectors $`(x,x^{-1},y,y^{-1})`$ lie in a subgroup of $`(\mathbb C^\times)^4`$ of rank at most two. The theorem gives an absolute bound for the number of solutions with no vanishing nonempty subsum on the left.

A vanishing two-term subsum cannot use one term of each radius, by absolute values. If both terms are from the same radius, their sum being zero fixes the common squared distance to be that radius squared plus $`w^2`$. A vanishing three-term subsum forces the remaining term to equal the right side and thus fixes a point on one circle. These possibilities give only a bounded number of further distances. Counting separately on each circle and subtracting intersections over pairs of orbits proves the claim.

## Count maps that move few points out of the set

Let $`P`$ be an $`N`$-point set with $`D(P)=o(N)`$ along a sequence of growing sizes. Put $`b(g)=|P\setminus gP|`$ for a plane isometry $`g`$. It is half the size of the symmetric difference, so $`b(g^{-1})=b(g)`$ and $`b(gh)\le b(g)+b(h)`$.

No nonidentity translation has $`b(g)\le8s`$. Otherwise splitting $`P`$ into maximal consecutive strings along the translation gives $`b(g)`$ strings, and the translation estimate gives $`D(P)\ge N/4-o(N)`$. Here we use $`s\le N^{1/2-\epsilon}`$.

Let $`\mathcal R`$ consist of orientation-preserving isometries with $`b(g)\le 2s`$. This family is finite since a map is determined by the images of two distinct points for a specified orientation, and the overlap has at least two points. The commutator of any two members is a translation with defect at most $`8s`$, hence the identity. If the family contains a nonidentity map it must be a rotation, and all members fix its center by commutativity. Otherwise the desired bound on the family is immediate.

Use this center as origin. Every rotation in $`\mathcal R`$ has finite order. Indeed, for an infinite-order rotation $`g`$ all noncentral points split into at most $`2s`$ strings along the rotation, since they cannot form a finite cycle. They therefore lie in at most $`2s`$ orbits of the rank-one group generated by $`g`$. The rotation estimate would give $`D(P)\ge (N-1)/2-1-O(s^2)`$, a contradiction.

Write $`K=|\mathcal R|`$. The rotations in $`\mathcal R`$ generate a finite cyclic group $`\Gamma`$ since their orders have a finite common multiple. Partition the noncentral points according to their $`\Gamma`$-orbits. In a part of size $`m<K/2`$, each point has at most $`m`$ images in $`P`$ under the $`K`$ maps. It therefore contributes at least $`K/2`$ to the sum of defects. That sum is at most $`2sK`$, so at most $`4s`$ points belong to such parts. The remaining points lie in at most $`2N/K`$ orbits. Applying the rotation estimate to them gives

```math
D(P)\ge \frac{N-1-4s}{2}-1-C(2N/K)^2 .
```

Consequently $`K=O(\sqrt N)`$. If $`P`$ is similar to a subset of the triangular lattice, normalize so its coordinates lie in $`\mathbb Q(\sqrt{-3})`$. For each of the rotations, two distinct points and their images lie in this field. The multiplier is the quotient of the differences, hence a root of unity in the field. There are only six such roots. Indeed twice its real part is a rational algebraic integer of absolute value at most two, and the possibilities $`\pm i`$ are outside the field. Thus $`K\le6`$ in this case.

There are at most $`2K`$ isometries with $`b(g)\le s`$. The orientation-preserving ones are already counted. If there is an orientation-reversing one $`g_0`$, the map $`g\mapsto g_0^{-1}g`$ injects all the orientation-reversing ones into $`\mathcal R`$.

## Apply the count

Take $`P`$ to minimize at size $`N`$. The square grid gives $`D(P)=O(N/\sqrt{\log N})`$ by the Landau–Ramanujan theorem. Every $`n`$-subset of $`P`$ minimizes and has exactly the same distance set as $`P`$, since $`f(n)=f(N)`$. Any similarity between two of these subsets has scale one and takes at most $`s`$ points of $`P`$ outside $`P`$. Starting from a fixed subset, at most $`2K`$ subsets are therefore similar to it. Division gives both asserted bounds.

One can also insert a numerical constant from a recent preprint. By Theorem 1.1 of Yuxuan Zhou, https://aixiv.online/pdf/2612.07813#page=1, a set with fewer than $`\lfloor N/2\rfloor`$ distances contains fewer than $`(5\sqrt{11}/2)\sqrt N`$ vertices of any single regular polygon. Each noncentral $`\Gamma`$-orbit lies on such a polygon when the group has order at least three. Thus, counting images in $`P`$ of any $`N-1`$ noncentral points,

```math
K(N-1-2s)\le (N-1)(5\sqrt{11}/2)\sqrt N.
```

This gives $`A(n)\ge (1-o(1))\binom Ns/(5\sqrt{11N})`$ using that preprint. The order of magnitude of the lower bound above does not depend on the preprint.
