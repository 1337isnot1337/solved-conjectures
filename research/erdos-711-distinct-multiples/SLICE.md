# A simultaneous projection test for the prime matching problem

[Issue 1367](https://github.com/1337isnot1337/solved-conjectures/issues/1367) · 12 December 2026 · Research reduction toward [Erdős 711(i)](https://www.erdosproblems.com/711)

## Result

Let $`s`$ distinct primes $`p\in(Q,2Q]`$ carry rows

```math
 R_p=\{b_p+jp:0\le j\lt L\}
```

in a common integer interval of diameter less than $`Q^2`$. Assume $`|U|\le s`$, where $`U=\bigcup_p R_p`$. This small-union assumption is necessary for a Hall obstruction on such rows. It already implies $`s\gg L^3`$ by [Chen and Korsky, Lemma 2.1](https://arxiv.org/pdf/2607.26450v2#page=3). Put $`K=s/L^3`$.

**Theorem.** Fix any finite $`T\subset\mathbb Z^d`$ with at least two elements. For sufficiently large $`L`$ there is a family $`\mathcal F`$ of $`\gg s`$ affine maps $`f:\mathbb Z^d\to\mathbb Z`$, each using a different prime $`p`$, with $`f(T)\subset R_p`$. Write $`A_t=\{f(t):f\in\mathcal F\}`$. All constants may depend on $`T,d`$ only.

1. For each $`t\in T`$, we have $`|A_t|\ll s/L`$ and each value at $`t`$ occurs at most $`O(s/L^2)`$ times.
2. For $`a,b\in T`$ distinct, the differences $`f(b)-f(a)`$ are nonzero and distinct as $`f`$ varies.
3. For $`a,b,c\in T`$ with $`a\ne b,a\ne c`$, including $`b=c`$, let

```math
 M_{a,b,c}(y,z)=\#\{(f,g)\in\mathcal F^2:
 f\ne g,\ f(a)=g(a),\ f(b)=y,\ g(c)=z\}.
```

Then, simultaneously,

```math
 \sum_{y,z} M_{a,b,c}(y,z)^{8/7}
 \ \ll\ (s/L)^2(1+K)^{1/7}.
 \qquad (1)
```

At $`s\asymp L^3`$ each projection has order $`L^2`$ and the mean $`8/7`$ power in (1) is bounded. For example, use $`T=\{0,1,\ldots,k\}`$. For any two positions $`a,b`$ join $`f(a)`$ to $`f(b)`$ for each map, using separate vertex sets. With $`b=c`$, (1) bounds the moment of the number of common neighbors of two different vertices on the $`b`$ side. The same selection works for all positions, and for grids in every fixed dimension.

**Robustness.** Even after retaining any $`\eta s`$ of the maps, with fixed $`\eta>0`$, the number of distinct pairs $`(y,z)`$ reached in (1) is

```math
 \gg_\eta \frac{(s/L)^2}{K^8(1+K)}.
```

Indeed, summing the multiplicities for that subfamily gives at least $`(\eta s)^2/|A_a|-s\gg_\eta sL`$ by counting pairs with a common value at $`a`$. Apply Hölder and (1). Thus when $`s=L^{3+o(1)}`$, every such subfamily reaches $`L^{4-o(1)}`$ pairs. A violation of this necessary condition for some fixed grid would rule out prime obstructions in that range. The result by itself gives no saving in the upper exponent for the matching problem.

## The count before selection

We recall the projection estimate used in [the list argument](PRIME.md#a-bound-for-lists), based on [Shin's prime-row lemma](https://github.com/La5u/erdos-711/blob/2fb09395ff8c05374229210a0979ffa41f727a47/paper/erdos711.tex#L180-L220) and [Katz and Tao, Theorem 1.1](https://arxiv.org/pdf/math/9906097v3#page=1).

Take a path $`p,x,q,z`$ with $`p\ne q`$, $`x\in R_p\cap R_q`$, $`z\in R_q`$, $`z-x\in 7q\mathbb Z\setminus\{0\}`$. For fixed $`p`$, count paths with $`(z-x)/7\equiv r\bmod p`$ by $`N_{p,r}`$. The four projections of the pairs $`(x+t,x+7t)`$, $`t=(z-x)/7`$, bound $`N_{p,r}`$ by the $`7/4`$ power of the largest of the four class sizes at $`b_p+jr`$ for $`j=1,4,5,7`$. The sum of squares of all these maxima is at most $`8s^2`$ because a nonzero difference in $`U`$ is divisible by at most one selected prime. Consequently

```math
 \sum_{p,r} N_{p,r}^{8/7}\le8s^2 .
 \qquad (2)
```

Write $`D(x)=|\{p:x\in R_p\}|`$. Every ordered pair of distinct rows meeting at $`x`$ contributes $`\gg L`$ paths. Since $`\sum N_{p,r}\le\sum N_{p,r}^{8/7}`$,

```math
 \sum_x D(x)^2\ll s^2/L+sL\ll s^2/L .
 \qquad (3)
```

The last step also follows from $`sL(L-1)\le s(s-1)`$ by uniqueness of the row through two points. Cauchy–Schwarz in (3) recovers $`s\gg L^3`$.

Call $`x`$ light if $`D(x)\le B s/L^2`$ for a sufficiently large fixed $`B`$. At most $`O(sL/B)`$ row incidences are at other points. Write $`\Lambda(y,z)`$ for the number of paths as above with the additional light endpoint $`y\in R_p\setminus\{x\}`$. We may require $`z`$ light too. A path with these two endpoints is determined by $`x`$, since the nonzero differences $`y-x,z-x`$ recover the two primes. Put $`\epsilon=1/7`$. We have

```math
 \sum_{y,z}\Lambda(y,z)\ll Ls^2,\qquad
 \sum_{y,z}\Lambda(y,z)^{1+\epsilon}
 \ll (s/L^2)^\epsilon Ls^2.
 \qquad (4)
```

For the first bound, allow $`L`$ choices of $`y`$ per path. For the second, let $`n(p,z)`$ count the paths ending at $`z`$ before choosing $`y`$. This refines $`N_{p,r}`$, since $`p,z`$ determine $`r`$. Thus $`\sum n(p,z)^{1+\epsilon}\le 8s^2`$. For each light $`y`$ sum $`n(p,z)`$ over at most $`B s/L^2`$ possible $`p`$, apply the power-mean inequality, and use the same $`L`$ choices per $`p`$.

## Why use three rotations?

Use three independent uniform coordinates of $`\theta\in(\mathbb R/\mathbb Z)^3`$. Write $`\|\cdot\|`$ for maximum distance to the nearest integer in those coordinates. Set $`J=\lceil 10 L^{1/3}\rceil`$. For nonzero $`r`$ write $`E(r)`$ for $`\|r\theta\|\le C/J`$, with any fixed constant $`C`$ large enough for the grid. Also let $`E(0)`$ hold identically. For nonzero integers $`r,t`$ define

```math
 H(r,t)=\frac{\max(|r|,|t|)}{\gcd(r,t)} .
```

Then

```math
 \Pr(E(r))\ll L^{-1},\qquad
 \Pr(E(r)\cap E(t))
 \ll L^{-1}\big(L^{-1}+H(r,t)^{-3}\big).
 \qquad (5)
```

For one coordinate, divide out the gcd by a measure-preserving multiplication. Take the larger absolute multiplier $`h`$ first. Conditional on its phase, the other phase is uniform on a translate of the grid of mesh $`1/h`$ by coprimality. The joint probability is at most $`(2C/J)(2C/J+1/h)`$. Cube this bound.

For fixed nonzero $`r`$, each reduced signed ratio $`t/r`$ determines $`t`$ uniquely. There are $`O(h)`$ such ratios of height $`h`$, so

```math
 \sum_{t\ne0} H(r,t)^{-3}\ll1.
```

This gives a bound independent of the sizes of the primes. In particular, for any finite set $`V`$ of $`m`$ distinct integers, with $`Z=\sum_{t\in V}\mathbf 1_{E(t)}`$, we have

```math
 \begin{aligned}
 \mathbb E Z^\epsilon &\ll (1+m/L)^\epsilon,
 \\ \mathbb E(\mathbf 1_{E(r)} Z^\epsilon)
 &\ll L^{-1}(1+m/L)^\epsilon\qquad(r\ne0).
 \end{aligned}
 \qquad (6)
```

The first follows by concavity, counting the possible zero separately. For the second, (5) and the height sum give $`\mathbb E(\mathbf 1_{E(r)} Z)\ll L^{-1}(1+m/L)`$, including the possible term $`t=0`$. Use Hölder with $`\Pr(E(r))`$.

## Sampling the maps

Take candidate maps

```math
 f(t)=x_0+p\,t\cdot h,\qquad h=(h_1,\ldots,h_d).
```

Choose $`x_0`$ from the central third of $`R_p`$, and $`h_i`$ positive multiples of seven at most $`\alpha L`$ for a sufficiently small fixed $`\alpha`$. Require $`|t\cdot h|\le L/8`$ on $`T`$ and distinct values on $`T`$. For each row there are $`\gg L^{d+1}`$ choices, since each forbidden equality removes $`O(L^{d-1})`$ step vectors. Require all values on $`T`$ light. For each fixed position and each row incidence, at most $`L^d`$ maps realize that incidence. Thus by taking $`B`$ large in (4) we still have $`\gg sL^{d+1}`$ candidates.

Partition the three-dimensional torus into $`J^3`$ half-open cubes of side $`1/J`$. Independently of $`\theta`$ choose $`d+1`$ independent uniform cubes. Keep a map if

* the phases of $`x_0,p h_1,\ldots,p h_d`$, formed by multiplying by $`\theta`$, fall in the corresponding cubes, and
* $`\|jp\theta\|\ge 1/J`$ for every $`1\le j\le L`$.

The second event alone has probability at least $`1-8L/J^3`$ by a union bound. Each map is therefore retained with probability $`\gg L^{-d-1}`$. At most one per prime is retained because of the separation condition. The expected number retained is $`\gg s`$, and the actual number never exceeds $`s`$.

For each $`t\in T`$ the phase of a retained value $`f(t)`$ lies in the sum of the chosen cubes with coefficients $`1,t_1,\ldots,t_d`$. This region is covered by a bounded number of cubes once the step cubes are known, up to translation by the independent first cube. Each point of $`U`$ therefore has probability $`O(1/L)`$ of lying in this region in phase. The expected number of possible values is $`O(s/L)`$. The multiplicity bound follows from lightness and the uniqueness per prime. The difference between values at distinct positions is nonzero and determines the prime.

## The joint count

Fix $`a,b,c`$ as in (1), and put $`u=b-a`$, $`v=c-a`$. Two retained maps with $`f(a)=g(a)=x`$, $`f(b)=y`$, $`g(c)=z`$ give one of the paths counted by $`\Lambda(y,z)`$. Fix such a path before sampling. Write $`h,h'`$ for step vectors on its two rows $`p,q`$. We must have

```math
 p\,u\cdot h=y-x,\qquad q\,v\cdot h'=z-x.
```

The two base points are then determined by the step vectors and $`x`$. For a pair to use the same chosen cubes it is necessary that $`\|\theta(p h_i-q h'_i)\|\le 1/J`$ for all $`i`$.

For fixed $`\theta`$ count pairs that are separated in their respective rows and can use the same cubes, before sampling the cubes themselves.

* If $`u,v`$ are proportional, take fixed nonzero integers $`l,m`$ with $`lu=mv`$. A necessary event is $`E(r)`$, where $`r=l(y-x)-m(z-x)`$. We have $`r\ne0`$ since $`p,q`$ are distinct and large compared with $`l,m`$ and the nonzero row differences have size below $`Q^2`$. More explicitly, equality would give $`q\mid l(y-x)`$, impossible since $`q\nmid l`$ and $`p\mid y-x`$. There are $`O(L^{d-1})`$ choices of $`h`$ by the first equation. Each leaves a bounded number of choices for $`h'`$ because the phases for each $`q h'_i`$ are $`1/J`$ separated and must be within $`1/J`$ of the corresponding phase on the first row.
* If $`u,v`$ are independent, there are only $`O(L^{d-2})`$ choices. Indeed $`\|\theta(p\,v\cdot h-(z-x))\|\ll1/J`$. The integer $`v\cdot h`$ has magnitude at most $`L/4`$. Separation for $`p`$ leaves a bounded number of such integers by packing in the torus. The two independent equations for $`h`$ now leave $`O(L^{d-2})`$ possibilities. As above there are boundedly many choices of $`h'`$ for each.

For any such pair, the conditional probability over the cubes of keeping it is at most $`J^{-3(d+1)}`$. A second path reaching the same endpoints in the same sample must have a center $`x'`$ satisfying $`E(x'-x)`$, since all retained values at $`a`$ fall in a region of diameter $`O(1/J)`$ in phase. The possible centers are distinct for distinct paths before selection. For one center in the sample there is at most one pair of maps by uniqueness per prime. Consequently the sampled multiplicity $`M_{a,b,c}(y,z)`$ when our pair occurs is bounded by $`Z`$ from (6), with $`V`$ the set of all these center differences including zero. Here $`|V|=\Lambda(y,z)`$.

Expand the power $`1+\epsilon`$ by summing $`M_{a,b,c}(y,z)^\epsilon`$ once per retained pair at those endpoints. In the proportional case the expected contribution from a fixed pre-selection path is bounded by

```math
 O\left(L^{-d-1} L^{d-1}\mathbb E(\mathbf 1_{E(r)}Z^\epsilon)\right)
 \ll L^{-3}(1+\Lambda(y,z)/L)^\epsilon.
```

In the independent case the same bound follows from $`L^{-d-1}L^{d-2}\mathbb E Z^\epsilon`$. Summing over all paths and applying (4),

```math
 \begin{aligned}
 \mathbb E\sum_{y,z} M_{a,b,c}(y,z)^{1+\epsilon}
 &\ll L^{-3}\sum_{y,z}\Lambda(y,z)(1+\Lambda(y,z)/L)^\epsilon
 \\ &\ll (s/L)^2(1+K)^\epsilon .
 \end{aligned}
```

With probability bounded below by a positive constant the sample has size $`\gg s`$ by its expectation and upper bound. Markov's inequality and a union bound over the fixed grid give a sample of this size satisfying all projection and moment bounds simultaneously. This proves the theorem.

## Scope and checks

The target is the maximum over starting positions in [Erdős (1992), equation (5)](https://hrj.episciences.org/125/pdf#page=3). See [the prior search and statement](PRIOR.md) and [the transfer theorem](transfer.md). Random rotations in the transfer and in [Pohoata and Zakharov, Lemma 4](https://arxiv.org/pdf/2411.13395#page=5) preserve many distinct directions under projection. Their Theorem 1 also gives homogeneous arithmetic Kakeya inequalities. The extra requirement here is the simultaneous control of common neighbors after selection. The three-coordinate estimate (5) is used when a step constraint and a second possible center are tested with the **same** rotation. The finite argument uses no unproved Kakeya bound. An additional search by author, paper number, arithmetic Kakeya, rotations, common neighbors, codegrees and prime rows found no earlier statement of (1) with this simultaneous selection. This search cannot establish priority.

[Exact checks](check_slice.py) test the rotations and the counting rules on small inputs. Run `python3 -I -B check_slice.py`. It made 5,760 exact rational comparisons for (5). On a square with four selected prime rows it tested 36 triples of positions, 24 proportional and 48 independent paths. Four of the 68 counted endpoint pairs had multiple centers. These examples test the local arithmetic, without the small-union hypothesis. Author-side check only. No independent review or Lean verification. The result is a necessary configuration for a near-extremal prime family, and the possibility of that configuration remains open.
