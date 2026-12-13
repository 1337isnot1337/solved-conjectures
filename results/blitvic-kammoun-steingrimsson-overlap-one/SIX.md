# Overlap one through length six

[Third-order transfer](TRANSFER.md) · [Analytic estimates](SPEED.md) · [Source and audit](SIX-AUDIT.md) · [Exact checks](check_six.py)

**Theorem.** Let $`\pi`$ be a permutation of length six whose two end letters are 2 and 5 in either order. Let $`N(j)`$ count permutations of length $`5j+1`$ with occurrences of $`\pi`$ starting at $`1+5i`$, $`0\le i\lt j`$. Further occurrences are allowed. There is a probability measure on $`[0,\infty)`$ with moments $`N(n+1)`$ for all integers $`n\ge0`$. Both ordinary and shifted Hankel forms are strictly positive, and the Stieltjes measure is unique.

This gives [Blitvić, Kammoun and Steingrímsson, Part II, Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44) for every pattern of lengths two through six, using their Proposition 5.2 and Theorems 4.2 and 8.4 on extreme end letters and gaps one and two. Indeed those cases leave just the pair above at these lengths. Larger lengths are outside this conclusion. In particular this is a partial result on the unrestricted conjecture. All statements here concern **overlap one**.

We prove the stronger compact moment assertion

```math
 B_j=\frac{(3j+1)!}{(5j+1)!}N(j),\qquad j\ge0,\quad N(0)=1 .
                                                               \tag{1}
```

The support is contained in $`[0,L^3]`$, where $`L=\int_0^1 (x(1-x))^{1/3}\,dx`$. We use the reduction of [Agent 22 in FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/5c530b143603d633caa805041921b9f0b0d6082b/problems/regular-packing-moment-positivity/im-results/overlap-one-t20-transmutation-agent22.md). The [uniform comparison](TRANSFER.md#4-comparison-along-two-lines) removes the restriction to short interior intervals.

## 1. The counts

By complementation take the first letter to be 2. With $`x_0,\ldots,x_j`$ the anchors in order, the [chain integral](README.md) reads for $`j\ge1`$

```math
 \frac{N(j)}{(5j+1)!}=
 \int_{0\lt x_0\lt\cdots\lt x_j\lt 1}
 \prod_{i=0}^{j-1}\left[x_i\frac{(x_{i+1}-x_i)^2}{2}(1-x_{i+1})\right]
 dx_0\cdots dx_j.                                                \tag{2}
```

Assign independent uniform labels to the positions. Given the anchors, each occurrence requires one specified position below its first anchor, two between in a prescribed order and one above its last anchor. Those positions are disjoint between occurrences. Every ranking of the labels has probability $`1/(5j+1)!`$, giving (2) independently of the order of the four other letters.

## 2. From the differential equation to a compact law

Use $`f(x)=x(1-x)`$ and the functions $`T,X,V,a,q`$ in [the potential estimates](SPEED.md). For $`0\lt x\lt y\lt 1`$ solve in the variable $`y`$

```math
 P'''(y)=w f(y)P(y),\qquad P(x)=1,\quad P'(x)=P''(x)=0 .
```

The quotient $`S(w;x,y)=P''(y)/w`$ extends to $`w=0`$. Its coefficients are

```math
 S_j(x,y)=\int_{x\lt t_0\lt \cdots\lt t_j\lt y}
 \prod_{i=0}^j f(t_i)
 \prod_{i=0}^{j-1}\frac{(t_{i+1}-t_i)^2}{2}
 \,dt_0\cdots dt_j .                                             \tag{3}
```

This follows by integrating the equation three times for $`P`$ and once for $`P''`$, then iterating. The coefficients extend continuously to closed intervals including $`x=0`$ or $`y=1`$.

For $`u=T(x),v=T(y)`$ put $`Y(v)=S(w;x,y)/(V(u)V(v))`$. Since $`d/dv=V(v)^{-1}d/dy`$ and $`a=V'/V`$, we get

```math
 Y'=-aY+\frac{V(v)}{V(u)}P(y),\qquad
 Y''=(a^2-a')Y+\frac{P'(y)}{V(u)},\qquad
 \frac{P'(y)}{V(u)}=w\int_u^v Y(t)\,dt .
```

The data at $`u`$ are $`Y=0,Y'=1`$. Thus [the transfer theorem](TRANSFER.md) and [the two estimates](SPEED.md) give a positive measure $`\nu_{x,y}`$ on $`[0,L^3]`$ with moments $`(3j+1)! S_j(x,y)`$. On every interior interval its density is positive for $`0\lt r<(T(y)-T(x))^3`$.

The measures extend weakly continuously to all closed intervals. Indeed their masses $`S_0(x,y)`$ are uniformly bounded, and integration of each polynomial varies continuously by (3). Uniform approximation gives the same conclusion for continuous test functions, including existence of a positive limiting functional at each boundary point. By the representation of positive functionals on a compact interval, these are finite measures.

## 3. Endpoint integration

Use the measures

```math
 \alpha(dx)=\delta_0(dx)+\frac{dx}{(1-x)^2}\quad(0\le x\lt 1),\qquad
 \beta(dy)=\delta_1(dy)+\frac{dy}{y^2}\quad(0\lt y\le1).
```

For fixed anchors in (3), integration over $`x\lt t_0`$ and $`y>t_j`$ supplies $`1/(1-t_0)`$ and $`1/t_j`$, respectively. For $`j\ge1`$ this leaves exactly (2), and for $`j=0`$ the integrand becomes one. In particular the two boundary atoms are included. Thus the mixture

```math
 \nu=\int_{x\lt y}\nu_{x,y}\,\alpha(dx)\beta(dy)
```

has the moments (1), including mass one. Weak continuity supplies measurability, and Tonelli applies to the nonnegative integrands. Every open subinterval of $`(0,L^3)`$ has positive mass, by taking $`x`$ close enough to zero and $`y`$ close enough to one in the interior.

## 4. Restoring the factorials

Since $`N(1)=1`$ we have $`B_1=1/30`$. Give $`R`$ the probability law $`30r\,\nu(dr)`$. Then $`\mathbb E R^n=30 B_{n+1}`$.

For $`i=0,1,2`$ take independent beta variables $`U_i`$ of first shape $`(7+i)/5`$ and total shape $`(5+i)/3`$, so the second shapes are positive. Take also independent rate-one gamma variables $`A,B`$ of shapes $`2,11/5`$, independent of the beta variables and of $`R`$. All factors in the following product are independent. The variable

```math
 Z=\frac{5^5}{3^3}\,R\, A B\prod_{i=0}^2 U_i
```

has moments $`N(n+1)`$. Indeed the multiplier of $`R`$ has moments $`(5n+6)!/(30(3n+4)!)`$, as follows by grouping the successive factors by residue class modulo five and three in the two factorials. This is an actual law for the original integer sequence.

Both Hankel forms are strictly positive because the law has infinite support in the positive half-line. Finally $`B_{n+1}\le L^{3n+3}`$, so $`N(n+1)^{1/(2n)}=O(n)`$ by the factorial ratio. The Stieltjes Carleman criterion gives uniqueness.
