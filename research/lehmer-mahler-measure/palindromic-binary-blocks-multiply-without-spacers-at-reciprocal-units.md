# Palindromic binary blocks multiply without spacers at reciprocal units

Let $`\alpha`$ be a nontorsion algebraic unit with reciprocal irreducible minimal polynomial of degree $`d`$. Write $`H=\log M(\alpha)>0`$, let $`u`$ count its conjugates on the unit circle, and put

```math
              \Pi_\alpha=\prod_{|z|>1}(1-|z|^{-1})^{-1},
```

where the product runs over expanding conjugates. Let $`P_b`$ be the set of distinct values of binary palindromes on the powers $`1,\alpha,\ldots,\alpha^{b-1}`$. Start with an arbitrary prefix of $`a`$ sites. Tile the subsequent sites by consecutive blocks of lengths $`b_1,b_2,\ldots`$, with no space between them. If each length satisfies

```math
                    (b_j+1)H>u\log b_j+2\log\Pi_\alpha,               \tag{1}
```

then **every** choice of a prefix value and one value from each $`P_{b_j}`$ gives a different ordinary binary sum at every complete boundary. Thus the exact count through $`t`$ blocks is

```math
                       |S_a(\alpha)|\prod_{j=1}^t |P_{b_j}|,           \tag{2}
```

where $`S_a(\alpha)`$ is the ordinary binary subset-sum set of the prefix and $`S_0=\{0\}`$. To obtain actual word alphabets, take one representative of each value. The prefix can instead consist of any collection of distinct word values. Condition (1) holds at every sufficiently large length for each fixed source.

## Why the last changed block suffices

In a collision choose the last block where the local values differ. If it starts at site $`c`$ and has length $`b`$, its signed word $`F`$ has $`F(\alpha)\ne0`$ and satisfies $`F(T)=T^{b-1}F(T^{-1})`$, including when its outer digits vanish. Every earlier signed digit lies below $`c`$. At each expanding conjugate $`z`$ the equality therefore gives

```math
                  |F(z)|\le\sum_{i=0}^{c-1}|z|^{i-c}
                     <\frac{1}{|z|-1}.
```

Its reciprocal conjugate satisfies $`|F(z^{-1})|=|z|^{-(b-1)}|F(z)|`$. At a unit-circle conjugate the bound is $`b`$. Multiplying over the inverse pairs gives the integer-norm contradiction

```math
           1\le |N_{\mathbb Q(\alpha)/\mathbb Q}F(\alpha)|
             \le \Pi_\alpha^2 b^u e^{-(b+1)H}<1.
```

The remaining case of different prefix values and identical later values is immediate. The argument treats even and odd lengths alike. It also allows a block in which each reflected pair has complementary bits, since two such words have an antireciprocal difference with the same absolute-value identity.

For a Salem number $`\alpha>1`$, $`H=\log\alpha`$, $`u=d-2`$, and $`\Pi_\alpha=(1-e^{-H})^{-1}`$. If $`0<H\le1`$, every integer $`b\ge4(d/H)\log(2d/H)`$ satisfies (1). Indeed $`1-e^{-H}\ge H/2`$, $`b\ge2/H`$ and $`bH>d\log b`$. For the last inequality put $`D=d/H`$ and use $`\log(4D\log(2D))\le3\log(2D)`$ and the increase of $`b/\log b`$ above $`e`$.

For the Salem root of $`T^4-T^3-T^2-T+1`$, condition (1) holds at lengths 15 and 16. With a three-site ordinary prefix, the respective supports have sizes 8, 179 and 156. Reducing integer vectors in the basis $`1,\alpha,\alpha^2,\alpha^3`$ gives exactly $`8\cdot179\cdot156=223392`$ sums across the adjoining blocks. Both palindrome counts include local collisions.

## How many choices each block contributes

Let $`h=\lim_{r\to\infty}r^{-1}\log|S_r(\alpha)|`$, which exists by submultiplicativity. Uniformly in $`b\ge2`$, with $`r=\lfloor b/2\rfloor`$, one has

```math
     \frac{|S_r(\alpha)|}{C_\alpha(r+1)^{u/2}}
             \le |P_b| \le 2|S_r(\alpha)|.                             \tag{3}
```

For $`b=2r+1`$ the centered palindrome consists of its middle bit and the trace of a value in $`\alpha S_r(\alpha)`$. The trace fibers have the stated polynomial bound. For $`b=2r`$, dividing a palindrome by $`\alpha^r`$ gives $`v+\alpha^{-1}\iota(v)`$ with $`v\in S_r(\alpha)`$, where $`\iota(\alpha)=\alpha^{-1}`$. Differences $`D`$ in one fiber satisfy $`\iota D=-\alpha D`$. At contracting conjugates the ordinary signed word for $`D`$ is bounded by a geometric series. The displayed identity bounds it at the expanding ones as well. Each unit-circle conjugate pair contributes only one real coordinate of size $`O(r)`$, since there $`\overline{D(z)}=-zD(z)`$. These differences lie in the fixed discrete power-basis lattice. Packing translates of a fixed small ball in the real span of the twisted eigenspace gives $`O_\alpha((r+1)^{u/2})`$ points. This also proves the odd bound with the usual anti-invariant trace kernel.

In particular $`b^{-1}\log |P_b|\to h/2`$. In the prescribed triangular tiling $`b_j=Lj`$, $`L`$ a fixed positive integer, keep the finitely many initial blocks preceding (1) as one ordinary prefix. At the boundary $`N=Lt(t+1)/2`$ the logarithm of (2) is $`(h/2+o_\alpha(1))N`$ for fixed $`L`$. For any $`c<Lh/2`$, each sufficiently late block supplies at least $`e^{cj}`$ choices simultaneously. The prefix in (2) contributes its joint support as one factor. The expanding-place construction treats product requirements on each initial block. [Independent ordinary blocks](independent-ordinary-blocks-from-conjugates-outside-the-unit-circle.md)

## A necessary starting length for full palindrome alphabets

For one fixed length $`b`$, exact multiplication of $`|P_b|`$ at every repetition would imply $`\log |P_b|\le b h\le bH`$. The first inequality follows by taking the limit in $`|P_b|^t\le |S_{bt}(\alpha)|`$. For the second, the ordinary binary values lie in a power-basis lattice box whose expanding sides are $`O_\alpha(|z|^{bt})`$, contracting sides are bounded, and unit-circle sides are $`O(bt)`$. Its lattice count is at most $`e^{btH+O_\alpha(\log(2bt))}`$.

In fact every reciprocal source with $`0<H\le e^{-6}`$ fails the full-alphabet repetition test at **every** length

```math
  1\le b\le 2\left\lfloor\frac{d}{4H}
          \bigl(\log(1/H)+\log\log(1/H)-3\bigr)\right\rfloor+1.       \tag{4}
```

Write $`D=d/2`$ and $`r=\lfloor b/2\rfloor`$. For $`r\ge1`$ the innermost $`\min(r,D)`$ binary choices can be supported on at most $`d`$ consecutive powers. Use pairs at an even-length block, or the middle bit followed by pairs at an odd-length block. The power basis gives $`|P_b|\ge2^{\min(r,D)}`$. A second lower bound is

```math
                        |P_b|\ge (1+\lfloor r/d\rfloor)^D.             \tag{5}
```

Each group of $`d`$ consecutive powers in the right half gives a rational basis of $`K=\mathbb Q(\alpha)`$. The maps $`v\mapsto v+\iota(v)`$ in the odd case and $`v\mapsto v+\alpha^{-1}\iota(v)`$ in the even case are linear over $`E=\mathbb Q(\alpha+\alpha^{-1})`$. Their images are lines over $`E`$, of rational dimension $`D`$. The first is the ordinary trace. The second has image $`(1+\alpha^{-1})E`$, as is seen by applying $`\iota`$. Thus the paired sites give $`q=\lfloor r/d\rfloor`$ disjoint bases in the relevant line.

For a rational vector list, the number of binary sums is at least the number of linearly independent sublists, counting the empty one. On adjoining a nonzero vector $`v`$, each occupied line parallel to $`v`$ gains at least one point. Induction on the old list and on its projection modulo $`v`$ now counts, respectively, the independent sublists avoiding and containing $`v`$. A zero vector can be discarded. In $`q`$ disjoint bases, the span of $`i`$ already chosen independent vectors meets each basis in at most $`i`$ members. Successive choices therefore give at least $`\binom Di q^i`$ unordered independent sublists of size $`i`$. Summing proves (5).

Put $`Y=\log(1/H)\ge6`$ and $`r_*=\lfloor d(Y+\log Y-3)/(4H)\rfloor`$. When $`1\le r\le2d`$, $`\min(r,D)\log2>(2r+1)H`$. At $`b=1`$ there are two choices. For $`2d\le r\le r_*`$ set $`v=r/d`$. The concave function $`\log v-4Hv-2H/d`$ is positive at $`v=2`$. At $`v=r_*/d`$ one has $`v\ge Y/(8H)`$ and $`4Hv\le Y+\log Y-3`$, so the function is at least $`3-\log8-2H/d>0`$. It is positive throughout the interval. Equation (5) then gives $`\log |P_b|\ge D\log v>bH`$. This proves (4). The obstruction concerns repeated full alphabets at a fixed width. A shorter alphabet or a single appearance of that width can still give a product.

## Transfer to a prime cycle at twice the usual norm width

Fix $`\alpha,L`$ and the initial prefix above. At density-one rational primes, every root $`x`$ of the minimal polynomial modulo $`p`$ preserves the entire product (2) through all boundaries $`N\le(2-\varepsilon)\log p/H`$, for any fixed $`0<\varepsilon<2`$. More precisely the exceptional count on $`X<p\le2X`$ is at most $`X^{1-\varepsilon/2+o(1)}`$.

To see this, count distinct signed native differences on each block. At $`b=2r+1`$, divide by $`\alpha^r`$ to obtain an algebraic integer fixed by $`\iota`$. At $`b=2r`$, divide by $`\alpha^r`$ to obtain an integer $`y`$ with $`\iota y=\alpha y`$. In either case choose the expanding member of each noncompact inverse pair. Its absolute coordinate is $`O_\alpha(|z|^r)`$ by a geometric series. At each compact pair the one real coordinate is $`O(b)`$. The omitted coordinates are determined by the displayed symmetry, and a complex expanding coordinate and its complex conjugate together have two real dimensions. In the resulting fixed real coordinate space the lattice is discrete, since these coordinates determine all Minkowski coordinates by a fixed real linear map. Counting points in the rectangular box by disjoint translates of a small ball gives at most $`C_\alpha e^{rH}(1+b)^{u/2}`$ possibilities. Including the fixed prefix, the number of distinct global signed differences through $`N`$ is therefore at most

```math
                     \exp\bigl(NH/2+O_{\alpha,L}(\sqrt N\log(2N))\bigr).
```

Use the last boundary at most $`(2-\varepsilon)\log(2X)/H`$. Every shorter difference extends by zeros, so the count covers all earlier boundaries. Each nonzero difference has an absolute integer norm at most $`N^d e^{(N-1)H}`$, hence has $`O_{\alpha,L,\varepsilon}(1)`$ prime divisors in the dyad. Outside their union exactly the native equalities hold. For a reduction at a prime ideal of residue degree two, the full ordinary norm bound already gives exact transfer at every such prime whenever $`N^d e^{(N-1)H}<p^2`$, since a nonzero difference in that ideal has norm divisible by $`p^2`$.
