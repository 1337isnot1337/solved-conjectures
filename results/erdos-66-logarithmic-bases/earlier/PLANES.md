# Nested plane sets and mixed sums with the past

This note supplies two inputs for the [integer construction](PROOF.md). They adapt [MathLab, §4 and Proposition 5.4](https://hexagonmath.org/pdf/2612.01081v1), [Cilleruelo, Ruzsa and Vinuesa, §3](https://arxiv.org/abs/0909.5024), and [Astronage, §§3–4](https://hexagonmath.org/pdf/2612.00888v1). We need the estimates for a growing family of nested sets, with constants independent of the number of rows.

Throughout $`r_{B,C}(n)`$ counts pairs in $`B\times C`$ summing to $`n`$, with $`r_B=r_{B,B}`$. All logarithms are natural.

## 1. A nested family

Let $`p`$ be a sufficiently large prime and $`K=\lceil\log p\rceil`$. There exist nested sets $`E_1\subseteq\cdots\subseteq E_K`$ in $`\mathbb F_p^2`$ with the following properties for $`1\le k,l\le K`$.

- $`|E_k|=k(p-1)+k(K-1)`$ and every affine line meets $`E_k`$ in at most $`2k+2`$ points.
- Uniformly for every target $`z`$, $`r_{E_k,E_l}(z)\le Ckl`$ for an absolute $`C`$.
- Also uniformly in $`z`$, $`r_{E_k,E_l}(z)=kl+O(\max(k,l)^{19/10})`$.

In particular the relative error tends to zero when the two indices are comparable and tend to infinity.

### The initial parabolas

For $`0\le t\le (p-1)/2-K`$ let color $`i`$ start with the points $`(x,x^2/(t+i))`$ for $`x\ne0`$. These curves are disjoint after removal of the origin. Write $`\chi`$ for the quadratic character with $`\chi(0)=0`$. For the two initial segments of lengths $`k,l`$, set

```math
S_{k,l}(t)=\sum_r\left|
\sum_{\substack{1\le i\le k,\ 1\le j\le l\\ i+j=r}}
\chi((t+i)(t+j))\right|.
```

For the two parabolas with denominators $`u=t+i`$ and $`v=t+j`$, the discriminant of $`x^2/u+(a-x)^2/v=b`$ after clearing denominators is $`4uv((u+v)b-a^2)`$. Thus temporarily restoring a labelled origin in each color gives $`1+\chi((t+i)(t+j))\chi((2t+i+j)b-a^2)`$ solutions at $`(a,b)`$ for colors $`i,j`$. The error for the labelled sets is at most $`S_{k,l}`$. Deleting the origins costs at most $`k+l`$ at nonzero targets and leaves no solutions at zero.

For $`k,l\le N\le 2K`$, the Weil bound for the quadratic character of a nonsquare monic quartic, as used in [Cilleruelo, Ruzsa and Vinuesa, Theorem 3.1](https://arxiv.org/pdf/0909.5024#page=9), gives $`\mathbb E_t S_{k,l}^2=O(N^3)`$ on the allowed interval. In detail, Cauchy–Schwarz costs at most $`2N`$ groups. After enlargement of the sum of squares to all translates, at most $`2N^2`$ quadruples with equal pair sums have identical unordered pairs and the other $`O(N^3)`$ have complete character sum $`O(\sqrt p)`$. The interval contains at least $`p/3`$ choices.

For each dyadic $`N`$ through the first power of two at least $`K`$, test lengths up to $`\min(K,N)`$ on a grid of spacing $`\lceil N^{9/10}\rceil`$ including both endpoints. There are $`O(N^{1/5})`$ pairs of tested lengths. Markov's inequality bounds the probability of any failure of $`S_{k,l}\le L N^{19/10}`$ on this grid by $`O(L^{-2}N^{-3/5})`$. Summing over the dyadic scales and taking $`L`$ a sufficiently large absolute constant gives one good translate. Moving to any pair of lengths between grid points changes the sum of absolute values by at most the number of altered index pairs, $`O(N^{19/10})`$. Apply the estimate at the smallest dyadic scale covering both lengths.

### Filling zero while preserving nesting

For each $`1\le i < j\le K`$ draw a uniform independent point $`u_{ij}`$ in the plane. Put $`u_{ij}`$ in color $`i`$ and $`-u_{ij}`$ in color $`j`$. The following choices can be made simultaneously.

1. All signed points are nonzero, distinct, and avoid every initial curve and its negative.
2. No three distinct signed points are collinear.
3. The only equalities of sums of two signed points are formal equalities after collecting coefficients of the underlying independent variables.
4. For each target, at most two underlying variables have a sign that pairs with a point of an initial curve at that target.

Indeed the union bound for the first condition is $`O(K^4/p^2+K^3/p)`$. For the second, triples from three variables have probability $`O(1/p)`$ of collinearity, and the same bound holds for an opposite pair and a third point, including possible degeneracies. This costs $`O(K^6/p)`$. For the third, a nontrivial equality has probability $`p^{-2}`$ since $`p>4`$, giving cost $`O(K^8/p^2)`$. For the fourth, at a fixed target each independent variable has probability at most $`2K/p`$ of contributing. A union bound over targets and triples costs $`O(p^2 K^6(K/p)^3)=o(1)`$.

Take $`E_k`$ to be the first $`k`$ complete colors. A line meets each parabola in at most two points, which gives the line bound. At zero the signed points supply exactly $`kl-\min(k,l)`$ representations, one for each ordered pair of different included colors. There are no other zero representations. Away from zero there are at most two representations using only signed points and at most eight involving one signed point. This proves the error estimate. The crude bound follows also from at most two solutions per ordered pair of initial curves. This is a nested version of the signed-pair device of MathLab, with one curve per color.

## 2. Triangular sets

Use $`V=(\mathbb F_p^2)^{16}`$, with projection $`\pi_i`$ to the first $`i`$ planes. Put $`M=p^{32}`$, $`L=\log M`$. Let $`J=J(p)\to\infty`$ with $`J\le\log\log\log p`$ and put $`W=\lfloor L/J^{64}\rfloor`$. For $`1\le h\le W`$ and $`1/J\le d\le 1`$ set

```math
m(h)=\min\{J,\lceil(\log(e+h))^{1/4}\rceil\},\qquad
k_d(h)=\left\lfloor\frac{d\sqrt L}{\sqrt{\pi h}\,m(h)^{15}}\right\rfloor.
```

For large $`p`$ these indices lie in $`[1,K]`$ and the expression before rounding in $`k_d(h)`$ is $`\gg J^{16}`$. When $`h`$ tends to infinity, so does $`m(h)`$.

Given functions $`F_i`$ on prefixes of length $`i-1`$, define $`T(k,m)`$ by the conditions

```math
(x_i,y_i-F_i(\pi_{i-1}z))\in E_{b_i},
\quad z=((x_i,y_i))_{i=1}^{16},\qquad
b_1=k,\quad b_2=\cdots=b_{16}=m.
```

Write $`T_d(h)=T(k_d(h),m(h))`$. All these sets use the **same** functions. They are nested under coordinatewise increase of the two indices. For any fixed pair of prefixes, the next plane count in a sum is a count for plane sets at a translated target. Thus, for every choice of functions,

```math
|T(k,m)|\le C_1 p^{16}k m^{15},\qquad
r_{T(k,m),T(k',m')}(z)\le C_1 k k'(mm')^{15}.
```

When the two first indices are comparable and diverge and the same holds for the two remaining indices, the last count is $`(1+o(1)) k k'(mm')^{15}`$ uniformly in the vector target and the functions. These statements follow by multiplying the successive bounds in Part 1. The constant $`C_1`$ is absolute.

## 3. Simultaneous control of old points

Fix a constant $`B\ge 1`$ and a constant $`d_0\in(0,1/2)`$. Given any $`D\subset V`$ of size at most $`B p^{16}\sqrt L`$, one can choose an invertible linear map $`G:V\to V`$ and the functions above so that, for every $`v\in V`$, $`1\le h\le W`$ and $`d\in\{d_0,1\}`$,

```math
|G(v-D)\cap T_d(h)|\le L\,\psi_B(h,d),
\qquad
\psi_B(h,d)=C_B\left(\frac{\sqrt d}{h^{1/4}}+
\frac{m(h)}{\log(e+h/d^2)}\right).
```

For $`\psi_B`$ only, use the uncapped $`\lceil(\log(e+h))^{1/4}\rceil`$ for $`m(h)`$ so that the bound is independent of $`p`$ and defined for every $`h\ge1`$. Here $`C_B`$ is independent of $`d_0`$ and $`p`$, though the threshold on $`p`$ may depend on both fixed constants. In particular $`\psi_B(h,1)\to0`$ as $`h\to\infty`$ and $`\sup_{h\ge1}\psi_B(h,d_0)\to0`$ as $`d_0\downarrow0`$. For the second assertion split the supremum at a large fixed $`h`$ and use monotonicity in $`d`$.

We spell out the uniformity since the small rows have little room for unwanted sums. Apply the prefix size argument of [Astronage, Lemma 3.2](https://hexagonmath.org/pdf/2612.00888v1#page=4) with $`A=\lceil B\sqrt L\rceil`$ and $`B'=40A`$. Thus in any $`G(v-D)`$ a fiber at depth four has at most $`B'p^8`$ points. A fiber at depth $`l`$ has at most $`B'p^a`$ points if $`a\ge1`$ is integral and $`4l+3a\ge48`$. Depth-13 fibers are collinear. For completeness, here is the argument.

Choose a uniform linear endomorphism. The expected sum of squared deviations of depth-four fiber sizes from $`|D|/p^8`$ is at most $`Ap^{16}`$ by the collision probability $`p^{-8}`$ for distinct points. At each depth $`l=0,\ldots,16`$, the expected count of ordered noncollinear triples in a common fiber is at most $`(Ap^{16})^3p^{-4l}`$, by independence on the two differences. The expected kernel size is at most 2. Sum these 19 quantities divided by their respective bounds. Some map satisfies every bound with multiplier 19 and is invertible since $`p>38`$. At depth four take the square root of the deviation bound and add the mean. A fiber of size $`u>2p`$ contributes at least $`u(u-1)(u-p)`$ triples since a line has $`p`$ points. This implies the asserted size bounds, and at depth 13 the triple bound is below one. Translations and reflection preserve the conclusions.

A test now specifies $`v,h,d`$. In a single test abbreviate $`m=m(h)`$ and $`k=k_d(h)`$. Take the first four functions zero. The number of survivors at depth four is at most $`C B' k m^3 p^{12}`$ by the number of accepted prefixes and the fiber bound. Use the following triples of starting depth, block length and parent fiber exponent from [Astronage, Lemma 4.2](https://hexagonmath.org/pdf/2612.00888v1#page=5).

```math
(l,b,a)=(4,3,8),\ (7,1,7),\ (8,1,6),\ (9,2,4),\ (11,2,2).
```

At each step choose one uniform vector of $`b`$ translations independently per depth-$`l`$ prefix. All continuations of that prefix share this vector. Each surviving point has probability at most $`(4m/p)^b`$ of passing the new tests, by the vertical line bound. If at most $`C_l B' k m^{l-1} p^{16-l}`$ points survived, the new count is a sum of independent prefix contributions each bounded by $`R=B'p^a`$, with total mean at most

```math
\mu=C_l 4^b B' k m^{l+b-1}p^{a+1}.
```

For such a sum $`Z`$, convexity on $`[0,R]`$ followed by independence and Markov gives

```math
\Pr(Z\ge z)\le\exp\left(\frac{(\exp(u)-1)\mu-uz}{R}\right)
\quad(u>0).
```

With $`u=1`$ and $`z=2\mu+Rp`$, the failure probability is at most $`\exp(-p)`$. This covers all $`2WM`$ tests at once. Fix the translations for this block, increase the absolute coefficient to $`C_{l+b}=2C_l4^b+1`$, and continue. The bound through depth 13 is $`O(B' k m^{12}p^3)`$.

Finally choose the last three translations independently per depth-13 prefix. Each prefix contributes at most $`R=4m`$ points. Its fiber is collinear and the projection to the first nonconstant plane of the line is injective, with an image meeting the translated plane set in at most $`2m+2`$ points. The total mean is at most $`\mu=C'_B d L/\sqrt h`$ by the bound through depth 13 and the definition of $`k`$. Apply the same inequality with

```math
u=\tfrac14\log(e+h/d^2),\qquad
z=\frac{\exp(u)\mu+4RL}{u}.
```

The failure probability is at most $`M^{-4}`$ per test. The bound on $`z/L`$ is at most $`\psi_B(h,d)`$ for a suitable $`C_B`$, proving the simultaneous assertion. All tests use the same final translations.
