# Erdős #324: generic index three on almost every quartic width ray

Erdős dot 1. Partial for $`f(x)=x^4+2x`$. A reduced fixed width ratio $`a/b>1`$ has densely many rational collision scales by [the two-pencil construction](dot1-quartic-rational-dilation-density.md). Nevertheless, for almost every ratio it admits **no rational-function collision in the scale**, or even a multisection of degree prime to 3. This distinguishes varying rational specializations from a single rational section. It does not settle integral collisions.

## A prime obstruction at zero scale

Use the unnormalized midpoint sums $`S,T`$, and a variable width scale $`L`$. The projective family over $`\mathbb Q(L)`$ is
```math
 aS^3-bT^3+L^2(a^3S-b^3T)W^2+4(a-b)W^3=0.
```
The fiber at $`L=0`$ is the smooth diagonal cubic
```math
 aS^3-bT^3+4(a-b)W^3=0.
```
Suppose $`p\ge5`$ divides $`a`$ to an exponent $`d`$ not divisible by 3, and $`x^3=-4`$ has no solution modulo $`p`$. The symmetric obstruction applies if $`p`$ divides $`b`$ instead. In the stated case $`p\nmid b`$, and the diagonal equation can be written
```math
 a S^3=b\big(T^3+4(1-a/b)W^3\big).
```
Over a finite extension $`K/\mathbb Q_p`$ of degree prime to 3, both its ramification index $`e`$ and residue degree $`f`$ are prime to 3. The cube-root failure persists in its residue field: the rootless cubic over $`\mathbb F_p`$ is irreducible of degree three. Therefore, for $`(T,W)\ne(0,0)`$,
```math
 v_K(T^3+4(1-a/b)W^3)=3\min(v_K(T),v_K(W)).
```
There is no cancellation at equality of the two valuations. A projective point would have both $`S\ne0`$ and $`(T,W)\ne(0,0)`$, so its equation would require $`ed=0\bmod3`$, a contradiction. Thus the diagonal fiber admits no point over extensions of $`\mathbb Q_p`$ of degree prime to 3.

Now complete at $`L=0`$ over $`\mathbb Q_p((L))`$. Every finite extension $`E`$ of this complete discretely valued field has degree $`e'[\bar E:\mathbb Q_p]`$ (residue characteristic zero), and a point on the generic cubic can be scaled to have integral homogeneous coordinates with a nonzero reduction. It would give a point on the diagonal fiber over $`\bar E`$. Hence no such $`E`$ of degree prime to 3 contains a point. Equivalently, any finite global field extension in which the generic curve has a point has degree divisible by 3: its base change to the completion is a product of finite extensions, whose degrees sum to its global degree. Intersect with a rational line for a divisor of degree three, so the generic index is exactly three. In particular no rational functions $`S(L),T(L)`$ satisfy the affine equation identically. Example: $`a/b=7/5`$, using $`p=7`$ and the noncube $`-4\equiv 3`$.

## Size of the obstructed set

The rootless primes for $`x^3+4`$ have Chebotarev density $`1/3`$, since the polynomial is irreducible with nonsquare discriminant and its Galois group over the rationals is $`S_3`$. The prime number theorem for this fixed splitting field gives the Mertens exponent $`1/3`$ for these primes. The one-dimensional upper sieve, as in [the width sieve](dot1-quartic-uniform-width-sieve.md) but with one forbidden residue at each rootless prime, gives $`O(Y/(\log(2+Y))^{1/3})`$ integers $`m\le Y`$ supported on the other primes.

An integer $`n\le B`$ with valuations divisible by 3 at all rootless primes away from 6 can be written $`n=u^3m`$, with $`u`$ supported on those primes and $`m`$ supported on the complement. Counting first $`u\le B^{1/6}`$ with the preceding sieve, and the rest with the trivial bound $`B/u^3`$, shows there are $`O(B/(\log(2+B))^{1/3})`$ possible $`n`$. For a reduced pair $`(a,b)`$ to evade the prime obstruction, both entries must be of that type. Thus the number evading it with $`a,b\le B`$ is $`O(B^2/(\log(2+B))^{2/3})`$. This holds also when restricting to coprime odd pairs, a positive-density set among all pairs. Almost every locally scalable ratio therefore has a generic index-three curve despite the real density of rational specializations. A statement about rational functions over $`\mathbb Q(L)`$ cannot be used here to exclude those specializations.
