# A bound for Manhattan equilateral sets from complementary cut sizes

**Partial theorem, 12 December 2026.** Let $`e(\ell_1^d)`$ be the largest size of an equilateral set in real Manhattan space. With natural logarithms,

```math
 e(\ell_1^d)\le \frac{d}{\pi}\log d+O\bigl(d\sqrt{\log d}\bigr).
 \tag{1}
```

There is no hypothesis on the coordinate orders, on the number of levels, or on the symmetries of the configuration. The proof gives a necessary distribution of the cut sizes for any sequence attaining the leading coefficient. The existence of such a sequence is unknown.

[Kusner's conjecture](README.md) asks for $2d$. The order $`O(d\log d)`$ is due to [Alon and Pudlák, Theorem 1.3](https://web.math.princeton.edu/~nalon/PDFS/l12.pdf). The [earlier joint estimate](joint.md) here gives leading coefficient $`(1+\sqrt5)/8`$. This note improves it to $`1/\pi`$. The logarithmic gap remains.

The main point is that the diagonal contribution from cuts larger than a given threshold is almost the same at almost every point. To bound the contribution from cuts of size around $b$, we can subtract the diagonals of the other chains up to size slightly below $m/b$, where $m$ is the number of points. This works even when $`b>\sqrt m`$. On a logarithmic scale the two sizes are related by reflection. A sine function gives the coefficient in (1).

## Cut notation

Scale all pairwise distances between distinct points to one. For every gap in the sorted distinct values of a coordinate take the smaller side $S$ of the resulting cut, breaking ties either way. Its weight $`w_S`$ is twice the gap and $`s=\lvert S\rvert`$. Index repeated sets separately. The smaller sides are covered by at most $2d$ chains of nested sets, one from each end of each coordinate. We keep them partitioned into these chains.

Let $P$ project orthogonally off the all-ones vector $`\mathbf{1}`$, and put $`v_S=P\mathbf{1}_S`$. Projecting the distance matrix on both sides gives

```math
 \sum_S w_S v_S v_S^{\mathsf T}=P,\qquad
 \sum_S w_S s(1-s/m)=m-1.
 \tag{2}
```

Indeed the matrix of distances is $J-I$, and projecting the distance matrix for a single cut gives $`-2v_Sv_S^{\mathsf T}`$. The second identity is the trace. For background see [Koolen, Laurent and Schrijver](https://ir.cwi.nl/pub/1171/1171D.pdf) and [the earlier proof](joint.md#equilateral-identity-and-chain-bound).

We recall the elementary chain estimate used there. Let $`S_j`$ be nested nonempty sets in increasing order and $`u_j`$ their unit indicator vectors, either all normalized before centering or all normalized after centering. For the uncentered choice take $`h_j=\log s_j`$. For the centered choice take $`h_j=\log(s_j/(m-s_j))`$ and require $`s_j\lt m`$. Then

```math
 \sum_{j=1}^k a_j u_j u_j^{\mathsf T}\preceq B I,\quad a_j\ge0
 \quad\Longrightarrow\quad
 \sum_j a_j\le B\left(1+\frac{h_k-h_1}{4}\right).
 \tag{3}
```

In both cases the inner products are $`\exp(-\lvert h_i-h_j\rvert/2)`$. Write $`\rho_j=\exp(-(h_j-h_{j-1})/2)`$ for $`j\ge2`$. Start with $`z=u_1`$ and add $`(u_j-\rho_j u_{j-1})/(1+\rho_j)`$ successively. Each new summand is orthogonal to all preceding vectors and makes the new inner product one. Test the matrix inequality on the final $z$. Its squared norm is

```math
 1+\sum_{j=2}^k \frac{1-\rho_j}{1+\rho_j}
 =1+\sum_{j=2}^k \tanh\frac{h_j-h_{j-1}}4
 \le 1+\frac{h_k-h_1}4 .
```

This allows equal successive sets as well.

Let $`L=\log m`$ and assume $m$ is large. Give the exponent $`\log s/L`$ of each cut mass $`w_S s(1-s/m)/m`$, defining a measure $`\mu`$ on $[0,1]$ of total mass $`1-1/m`$. Write

```math
 \alpha=\frac{dL}{2m}.
```

We need only consider $`\alpha\le 2`$, since otherwise $`m\lt dL/4`$. For any $`0\le u\le v\le1`$, summing the centered form of (3) gives

```math
 \mu([u,v])\le \alpha\left(v-u+\frac5L\right).
 \tag{4}
```

Indeed each chain has $`h`$-span at most $`(v-u)L+\log 2`$ since $`s\le m/2`$.

## Almost constant diagonals

For $`1\le t\le m/2`$ set

```math
 G(t)=\frac1m\sum_{s>t} w_S s(1-s/m),\qquad
 B_i(t)=\sum_{s>t} w_S v_S(i)^2 .
```

The key estimate is

```math
 \sum_i (B_i(t)-G(t))^2 \le \frac{2m}{t}.
 \tag{5}
```

In fact $`G(t)`$ is the average of the $`B_i(t)`$. Subtracting that average from the vector of squared entries of $`v_S`$ gives $`(1-2s/m)v_S`$. By (2) the matrix with columns $`\sqrt{w_S} v_S`$ has operator norm at most one. Apply it to the coefficients $`\sqrt{w_S}(1-2s/m)`$ on the cuts with $`s>t`$, zero elsewhere. The sum of their squares is at most $`\sum_{s>t} w_S\le 2m/t`$ by the trace in (2).

Two further bounds follow directly from (2). For every point $i$,

```math
 \sum_{S\ni i} w_S\le4.
 \tag{6}
```

Indeed the centered entry at a member is at least $1/2$. In a chain $r$ order the points of its union by first inclusion, breaking ties arbitrarily. For a point of rank $k$,

```math
 \sum_{S\in r,\ S\ni i} w_S\le 4/k.
 \tag{7}
```

Test (2) on the indicator of the first $k$ points. Every set counted on the left contains all of them and gives inner product at least $k/2$.

## Estimate on a range of sizes

Put $`K=L^{10}`$. Fix real numbers $`K\le a\le b\le m/K^2`$ and set $`t=m/(bK)`$. Thus $`t\ge K`$. We prove that

```math
 \mu\left(\left[\frac{\log a}{L},\frac{\log b}{L}\right]\right)
 \le \frac{\alpha}{L}\bigl(\log(b/a)+5\bigr)
          \left(G(t)+\frac4L\right)+O(L^{-8}).
 \tag{8}
```

All error bounds here are uniform. Fix one chain $r$ with sets of size in $[a,b]$. Call these its selected sets and write $U$ for the largest of them.

**Removing the means.** For $z$ supported on $U$ we have

```math
 \sum_{S\ \text{selected}} w_S\langle \mathbf{1}_S,z\rangle^2
 +\sum_{\substack{S\notin r\\ s\le t}} w_S\langle \mathbf{1}_S,z\rangle^2
 \le (1+O(K^{-1/2}))\|z\|^2.
 \tag{9}
```

The sums are disjoint, even if $`t\ge a`$. With centered indicators this is immediate from (2). To restore the means, use the triangle inequality for the vector of weighted inner products. The squared norm of the added vector is at most

```math
 b\|z\|^2\left(
 \sum_{S\ \text{selected}} w_S(s/m)^2+
 \sum_{s\le t} w_S(s/m)^2\right)
 \le \|z\|^2\left(4b^2/m^2+2bt/m\right).
```

For the first sum, test (2) on $`\mathbf{1}_U`$. Each selected $S$ contributes $`w_S s^2(1-\lvert U\rvert/m)^2`$, so $`\sum_{S\ \text{selected}}w_S s^2\le4b`$. For the second use $`\sum_S w_S s\le 2m`$. This proves (9). Keeping the selected chain separate is essential when $`b>t`$.

**Subtracting the other diagonals.** Remove from $U$ the following points.

* Remove every $i$ with $`B_i(t)>G(t)+1/L`$. Across the entire configuration this exceptional set has size at most $`2mL^2/t`$ by (5).
* In chain $r$ remove the points of rank at most $`\lceil4L\rceil`$.

Write $`U'`$ for what remains. At every $`i\in U'`$ we have

```math
 \sum_{\substack{S\notin r,\ s\le t\\i\in S}}w_S
 \ge 1-1/m-B_i(t)-2t/m-1/L
 \ge 1-G(t)-3/L .
 \tag{10}
```

Indeed the centered diagonal from all cuts of size at most $t$ is $`1-1/m-B_i(t)`$. Replacing the squared centered entries by the ordinary indicators loses at most $`\sum_{s\le t}w_S(s/m)^2\le 2t/m`$. Removing the chain costs at most $`1/L`$ by (7).

For nonnegative $z$ supported on $`U'`$, the second sum in (9) is at least its diagonal contribution. Use (10) and $`K^{-1/2}=L^{-5}`$ to conclude, for sufficiently large $m$, that

```math
 \sum_{S\ \text{selected}} w_S\langle \mathbf{1}_{S\cap U'},z\rangle^2
 \le (G(t)+4/L)\|z\|^2 .
 \tag{11}
```

The same inequality holds for signed vectors by replacing them by their entrywise absolute values on the left.

**Counting the retained mass.** Keep only the selected sets for which $`\lvert S\cap U'\rvert\ge s/2`$. The restricted sets are nested and have sizes between $a/2$ and $b$. The uncentered form of (3) applied to (11) gives

```math
 \sum_{S\ \text{kept}} w_S \lvert S\cap U'\rvert
 \le (G(t)+4/L)\left(1+\tfrac14\log(2b/a)\right).
```

To recover the full sum of $`w_S s`$ for the selected sets, it suffices to add at most twice the total weight of removed incidences, counting each removed member of a set with that set's weight. This also pays for the discarded sets, which lost more than half their members.

Over all chains the first removal costs at most $`8m L^2/t`$ in incidence weight by (6). In each chain the sum of the weights of the selected sets is at most $4/a$ by (7) at the last rank of the smallest selected set. The second removal therefore costs at most $`2d\lceil4L\rceil(4/a)`$ overall. After dividing by $m$ both errors are $`O(L^{-8})`$ since $`a,t\ge K`$ and $`\alpha\le2`$. Summing over the chains and using $`s(1-s/m)\le s`$ gives (8).

## Reflection and the constant

Define $`H(x)=\mu([1-x,1])`$ on $[0,1]$. Thus $`H(0)=0`$, $`H(1)=1-1/m`$ and, by (4),

```math
 0\le H(y)-H(x)\le \alpha(y-x+5/L)
 \qquad(0\le x\le y\le1).
 \tag{12}
```

We claim that uniformly on this interval,

```math
 H(x)\le\alpha\int_0^x H(1-z)\,dz+O(L^{-1/2}).
 \tag{13}
```

To see this, partition $`[1-x,1]`$ into intervals of length at most $`L^{-1/2}`$, using at most $`\lceil\sqrt L\rceil`$ intervals. We may take all the intervals except the last to have length $`L^{-1/2}`$. Put $`\kappa=(\log K)/L`$. Intervals meeting the part outside $`[\kappa,1-2\kappa]`$ have total mass $`O(L^{-1/2})`$ by (4), since $`\kappa=O((\log L)/L)`$.

For any remaining interval $[u,v]$ apply (8) with $`a=m^u`$, $`b=m^v`$. We have $`G(t)\le H(v+\kappa)`$. By (12) this last value is at most $`H(y)+O(L^{-1/2})`$ at every $`y\in[u,v]`$. Consequently

```math
 \mu([u,v])\le\alpha\int_u^v H(y)\,dy+O(1/L).
```

Sum the inequalities. Shared endpoints can only increase the upper bound. Changing variables $`y=1-z`$ proves (13).

The operator $`Tf(x)=\int_{1-x}^1 f(y)\,dy`$ has symmetric kernel $`\mathbf{1}_{x+y\ge1}`$. The positive test function $`\phi(x)=\sin(\pi x/2)`$ on $`(0,1]`$ satisfies $`T\phi=(2/\pi)\phi`$. Multiplying (13) by $`\phi`$ and integrating gives

```math
 \left(1-\frac{2\alpha}{\pi}\right)\int_0^1 H(x)\phi(x)\,dx
 \le O(L^{-1/2}).
```

By (12) and $`\alpha\le2`$, $`H`$ is at least $1/2$ throughout $`[7/8,1]`$ for large $m$. Therefore $`\alpha\ge\pi/2-O(L^{-1/2})`$, proving

```math
 m\le \frac d\pi\log m+O\bigl(d\sqrt{\log m}\bigr).
```

This also holds in the omitted case $`\alpha>2`$. For $`m=e(\ell_1^d)`$ the signed axes give $`m\ge2d`$. The bound just proved first gives $`m=O(d^2)`$ by $`\log m\le \sqrt m`$, then $`m=O(d\log d)`$. Thus $`\log m=\log d+O(\log\log d)`$, yielding (1).

## Necessary distribution at the leading coefficient

Suppose a sequence has $`d\to\infty`$ and $`m/(d\log d)\to1/\pi`$. Then $`\alpha\to\pi/2`$, and for every $`0\le x\le1`$ we have

```math
 \frac1m\sum_{s\le m^x} w_S s(1-s/m)
 \longrightarrow 1-\cos(\pi x/2).
 \tag{14}
```

Indeed (12) gives a uniformly convergent subsequence from every subsequence, by taking limits on a countable dense set and then using a finite mesh. Any limit $h$ is continuous with $`h(0)=0`$ and $`h(1)=1`$. By (13) it satisfies $`h\le(\pi/2)Th`$. The difference between the two sides integrates to zero against $`\phi`$, so continuity forces equality everywhere. Hence $`h'(x)=(\pi/2)h(1-x)`$ and $`h''=-(\pi/2)^2h`$. The endpoint values force $`h=\phi`$. Thus the whole sequence converges to $`\phi`$. A single exponent has mass at most $`5\alpha/L`$ by (4), so the choice of endpoint convention does not affect (14).

## Scope and checks

This is a written argument for [issue 1401](https://github.com/1337isnot1337/solved-conjectures/issues/1401). It uses the cut normalization and chain estimate of [the earlier joint bound](joint.md). The complementary ranges, tail variance estimate and reflected integral inequality are the additional steps. The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/1401#issuecomment-7649823345) concerns the precise unrestricted question. A follow-up search on 12 December for the leading coefficient, nested cuts and logarithmic estimates found no earlier instance of (1) or (14). This is a bounded search.

In the author's check, (5) uses centered diagonal entries, (9) separates the tested chain to avoid charging its mean twice, and (10) accounts for the loss when reverting to uncentered entries. The small and large ends of the size range in (13) are controlled by (4) even for atoms. No numerical search, independent review or Lean verification is used in this proof.
