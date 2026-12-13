# A near-quadratic bound for binary digit changes

Let $b,c\ge2$ be fixed coprime integers, $`\theta=\log_b c`$, $H\ge1$ an integer and $`M=\lceil512H/\theta\rceil`$. For every $\epsilon\gt0$, uniformly in the positive integer $a$ with $`b\nmid a`$,

```math
F=\#\left\{(h,j):1\le h\le H,\ 0\le j\lt M,\quad
\left\|\frac{ac^j}{b^h}\right\|\ge\frac1{4bc}\right\}
\gg_{b,c,\epsilon} H^{2-\epsilon}.
```

Here $`\|\cdot\|`$ denotes distance to the nearest integer. The constant is ineffective. In particular the first $m$ powers of three have $`m^{2-o(1)}`$ binary digit changes in total. The same lower bound holds after multiplying them all by an arbitrary odd positive integer, even counting only the lowest $O(m)$ positions.

This strengthens the [elementary cube bound](cube-sections.md) at the cost of using the [S-adic Subspace Theorem, Schlickewei, as stated in Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf). The proof uses only the initial triangle construction from that note. The main new constraint is on the sum of the sides of triangles meeting one vertical line. It arises by comparing the same rational centers at the real place and at the primes dividing the two bases.

## Geometry and arithmetic of the records

Use the [small-residue triangles](cube-sections.md#1-a-disjoint-family-of-triangles). To recall the data, for each pair with distance strictly below $1/4$, let $m$ be the nearest integer and take $`\xi=mb^h/c^j`$. Keep each distinct rational once. Its lower coordinates are

```math
A=-u,\qquad B=v\theta,\qquad C=\log_b(4|a-\xi|),
\qquad r=-A-B-C\gt0,
```

where $u$ is the largest exponent up to $H$ for which the reduced numerator is divisible by $b^u$, and $v$ is the least nonnegative exponent for which the denominator divides $c^v$. For zero use $u=H$, $v=0$. The triangle is

```math
x\ge A,\qquad y\ge B,\qquad x+y\le-C.
```

The triangles have disjoint interiors, lie in $`-H\le x\le0`$ and have $0\le B\lt L=M\theta$ and $r\le H$. We will use the three bounds proved there,

```math
\sum r\le H+F,\qquad
\left|([-H,0]\times[0,L])\setminus\bigcup T_\xi\right|\le\theta F,
\qquad \frac12\sum r^2\ge HL-\theta F .
```

Fix a vertical line $x=x_0$ away from the finitely many triangle vertices. The triangles that it meets cut out intervals with lower end $B$ and upper end $`-C-x_0`$. These intervals have disjoint interiors. Write $\lambda$ for an interval's length.

## The interval bound

Fix a real $K\ge2$. For all sufficiently large real $R$, depending only on $b,c,K$, the following holds. Take any nonempty collection of the intervals on a single line for which

```math
R/K\le r\le R,\qquad \lambda\ge r/4,
\qquad W:=\max(-C-x_0)-\min B\le64R.
```

Then

```math
\sum r\le W+2R.
```

**Proof.** The number $n$ of intervals is at most $256K$. Arrange them by increasing $B_i$. Consecutive values of $B_i$ differ by at least $R/(4K)$. The quantity

```math
P=-\min A_i-\min B_i-\min C_i
=W+x_0-\min A_i
```

is at most $W+R$. Suppose that the bound fails along a sequence $R\to\infty$, so $`\sum_i r_i\gt P+R`$. Pass to a fixed $n\ge2$ and fixed indices where the three minima are attained.

Let $S$ consist of infinity and the primes dividing $bc$, with $`|\ell|_\ell=1/\ell`$ for prime $\ell$. Use the difference vector

```math
D=(\xi_2-\xi_1,\ldots,\xi_n-\xi_1).
```

At each place we take $n-1$ linear forms on this vector. Choose one index $i_0$ and take the differences $`\xi_i-\xi_{i_0}`$ for every $i\ne i_0$. This is an invertible change of coordinates since all differences from index 1 can be recovered. The index $i_0$ may vary with the place.

- At the primes of $b$, root the differences at a minimum of $A$. Each difference is divisible in these local rings by $b^{u_i}$, so the product of its absolute values over these primes is at most $b^{A_i}$.
- At the primes of $c$, root at a minimum of $B$. Each difference has denominator dividing $c^{v_i}$, so the corresponding product is at most $`c^{v_i}=b^{B_i}`$.
- At infinity root at a minimum of $C$. Each difference has absolute value at most $`2|a-\xi_i|\le b^{C_i}`$.

Writing $L_{j,w}$ for these forms, we obtain

```math
\prod_{w\in S}\prod_{j=1}^{n-1}|L_{j,w}(D)|_w
\le b^{P-\sum_i r_i}\lt b^{-R}.
```

Multiply $D$ by $`b^{\max A_i}c^{\max v_i}`$. This clears all denominators and divides out a common power of $b$. The multiplier is an $S$-unit, so the product is unchanged. Dividing the resulting integer vector by its gcd to obtain a primitive vector $d$ can only decrease the product. Its supremum norm satisfies

```math
\|d\|_\infty\le b^{\max A_i+\max B_i+\max C_i}
\le b^{64R}.
```

Indeed $`\max A_i\le x_0`$, $`\max B_i\le\min B_i+W`$ and $`\max C_i\le-x_0-\min B_i`$. Thus the exponent is at most $W$. These estimates depend on local ranges, even if $a$ and the row numbers are arbitrarily large.

For $n=2$ the product is at least one by the product formula for a nonzero integer, already a contradiction. Otherwise the displayed product for $d$ is below $`\|d\|_\infty^{-1/64}`$. The S-adic Subspace Theorem puts all such $d$ into finitely many proper rational linear subspaces. On a subsequence we get one fixed relation

```math
\sum_i e_i \xi_i=0,\qquad \sum_i e_i=0
```

with integer coefficients, not all zero. Take the largest index $j$ with $e_j\ne0$. Since $j\ge2$, the separation implies $v_j-v_{j-1}\to\infty$. By minimality of $v_j$ some prime $\ell$ dividing $c$ satisfies

```math
-\mathop{\mathrm{ord}}_\ell(\xi_j)\gt (v_j-1)\mathop{\mathrm{ord}}_\ell(c).
```

After a further subsequence this prime is fixed. For every earlier nonzero term the denominator divides $c^{v_{j-1}}$. Hence $`e_j\xi_j`$ eventually has strictly larger $\ell$-adic absolute value than all the other terms. It cannot cancel. This proves the uniform interval bound.

## From lines to a moment estimate

Fix $`0\lt\epsilon\le1/100`$ and choose $K$ so large that $`K^{-\epsilon}\le1/16`$. Let $R_0\ge1$ be a threshold for the interval bound with this $K$. For $R\ge R_0$ write $`T=\min(R,H)`$. We claim

```math
\frac34\sum_{R/K\le r\le R}r^2
\le\frac{17}{16}\left(\theta F+\frac12\sum_{r\le R}r^2\right)
+4HT+2T\sum_{r\gt R}r.
```

On a vertical line retain the intervals with $`R/K\le r\le R`$ and $`\lambda\ge r/4`$. All lie in $`[0,L+T]`$. Remove the interiors of the intervals with $r\gt R$ from this segment. Let $U$ be the remaining length and let $N$ be the number of removed intervals. At most $1+N$ components of positive length remain.

In each component group the retained intervals from bottom to top, closing a group as soon as the next interval would make its span exceed $64T$. Every group except possibly the last in its component accounts for more than $63T$ of distance between consecutive group starts, since every retained interval has length at most $T$. So the number of groups is at most $`U/(63T)+1+N`$.

For $R\le H$ apply the interval bound to each group. For $R\gt H$ apply it with scale $H$ if $H\ge R_0$, which is enough since we can assume this for the theorem. Indeed $r\ge R/K\ge H/K$. Each group pays at most its span plus $2T$. The spans are disjoint up to endpoints. The sum of the retained side lengths is therefore at most

```math
U+2T\left(\frac{U}{63T}+1+N\right)
\le\frac{17}{16}U+2T(1+N).
```

Integrate in $x_0$. Each triangle of the indicated size contributes $r$ on a set of width $3r/4$, including sections extending above $L$. The integral of $N$ is at most $`\sum_{r\gt R}r`$. In the original rectangle the integral of the remaining length is at most the uncovered area plus the areas of the smaller triangles. The extension above $L$ adds at most $HT$. This gives the claim.

Put $`Z=\sum r^{2-\epsilon}`$. Integrate the claim against $`\epsilon R^{-1-\epsilon}\,dR`$ from $R_0$ to infinity. On the left each $r\ge R_0$ occurs for $`r\le R\le Kr`$, giving coefficient at least $45/64$ in front of its contribution to $Z$. The omitted small sides contribute at most $`R_0^{1-\epsilon}(H+F)`$ to $Z$. On the right use

```math
\begin{aligned}
\int_0^\infty\epsilon R^{-1-\epsilon}\min(R,H)\,dR
&=\frac{H^{1-\epsilon}}{1-\epsilon}
\\ \int_0^r\epsilon R^{-1-\epsilon}\min(R,H)\,dR
&\le\frac{\epsilon r^{1-\epsilon}}{1-\epsilon}.
\end{aligned}
```

It follows that

```math
\left(\frac{45}{64}-\frac{17}{32}-\frac{2\epsilon}{1-\epsilon}\right) Z
\le O_{b,c,\epsilon}(H+F)+5H^{2-\epsilon}.
```

The coefficient exceeds $1/8$. But $`Z\ge H^{-\epsilon}\sum r^2\ge 2H^{-\epsilon}(HL-\theta F)`$, with $L\ge512H$. This proves the desired bound for large $H$. To include smaller $H$, the pair $`(1,0)`$ always contributes since $`b\nmid a`$.

## Consequences and the remaining gap

For $`(b,c)=(2,3)`$ the [digit transfer](cube-sections.md#digit-changes) loses a factor of at most four. In the [frequency mixture](cube-sections.md#one-distribution-for-every-nonzero-frequency), assign mass $`H^{-2+\epsilon}`$ per pair. The total mass is $`O_\epsilon(k^\epsilon)`$ and every nonzero frequency receives a cost bounded below in terms of $\epsilon$ before normalization. Thus for each subset $X$ of density $\beta$ modulo $q=2^k$,

```math
|X+S_q|-|X|\gg_\epsilon q\beta(1-\beta)k^{-\epsilon}.
```

Here $S_q$ consists of zero and the residues of the 3-smooth numbers up to $q$. Using the [prefix transfer](cube-sections.md#consequence-for-schnirelmann-density), for each set $B$ of Schnirelmann density $`0\lt\alpha\lt1`$ and all sufficiently large $N$ depending only on $\alpha,\epsilon$,

```math
\frac{|((B\cup\{0\})+A)\cap[1,N]|}{N}
\ge\alpha+c_\epsilon\alpha(1-\alpha)(\log N)^{-\epsilon},
\qquad A=\{0\}\cup\{2^i3^j:i,j\ge0\}.
```

The constant $c_\epsilon$ is positive for each fixed $\epsilon$. The interval argument uses an unbounded dimension as $\epsilon$ tends to zero. It gives no positive lower bound uniform in $\epsilon$. Thus [Erdős #1146](https://www.erdosproblems.com/1146) remains open.
