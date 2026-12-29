# How much of one classical modular block can an infinite Sidon set keep?

**Later exact templates.** [Yi Yu’s first paper](https://zenodo.org/records/24763287/files/ext_erdosproblems_44_erdos_44_sc_ext1.pdf#page=2) treats two templates in Singer groups. The [second paper](https://zenodo.org/records/24763331/files/ext_erdosproblems_44_erdos_44_sc_ext2.pdf#page=2) realizes the pattern consisting of $1$ and the terms $`1+p^j`$ for every odd prime $p$ through a window of length $`\lfloor q^\beta\rfloor+1`$ with fixed $`0<\beta<1/2`$. It uses a Singer or Bose–Chowla group according to the prime. The [28 November construction](https://github.com/1337isnot1337/solved-conjectures/blob/ed17d3d01cdadf8979667a6ff51fa2eb018c4a87/research/erdos-44-sidon-extension/frobenius-prefixes.md) allows general affine offsets and steps for finite subsets. The two papers appeared on 2 December.

[Collision count over finite fields](collision-count.md) · [Checks](check-profile.py) · [Earlier extension estimate](averaged-block.md)

This is a partial result for [Erdős 329](https://www.erdosproblems.com/329) and [44](https://www.erdosproblems.com/44). It rules out improving Krückeberg's constant merely by choosing better shifts and subsets of single periods of the three classical constructions. It does **not** settle the two problems.

## Statements

Let $`A\subseteq\mathbb N`$ be a fixed Sidon set. Let $`S\subseteq\mathbb Z/L\mathbb Z`$ run through affine images of Singer, Bose–Chowla or Ruzsa sets, with $`L\to\infty`$. An affine image permits both a translation and an invertible multiplier. Write
```math
B=\{b\in A:b\bmod L\in S\}.
```
Both $`B`$ and $`S`$ may change with $`L`$.

**One period.** For integers $`m\ge0`$ with $`m/L\to s\in[0,1]`$,
```math
\limsup \frac{|B\cap[m,m+L)|}{\sqrt L}\le\frac{2+s}{3}.
```
Thus at most a proportion $`2/3+o(1)`$ survives in the initial period. For arbitrary nonnegative shifts, the limsup with denominator $`\sqrt{m+L}`$ is at most $`1/\sqrt2`$ and this is sharp. The bound with this constant also holds for shorter intervals with denominator $`\sqrt X`$ if their right endpoints $`X`$ satisfy $`X/\sqrt L\to\infty`$.

**Arbitrary lifts.** Even if one can choose a different period for each residue, for $`X/\sqrt L\to\infty`$ one has
```math
\limsup\frac{|B\cap[1,X]|}{\sqrt X}\le\frac{20}{27}.
```
Thus any solution of the Erdős–Krückeberg conjecture must obtain a positive proportion of its elements at record scales from outside every such modular set with $`L=o(X^2)`$. The assertion applies to a single modular set at each scale, including all its integer representatives. It gives no such restriction on a union of unrelated blocks.

The mechanism is a constraint on **every** limiting density profile. It uses the whole fixed set $`A`$ to supply arbitrarily many early points. An obstruction from just one missing point, as in the [earlier deletion argument](../../docs/erdos-kruckeberg-research.md), gives a different estimate.

## 1. A constraint from many earlier points

We can assume $`\limsup_{X\to\infty}|A\cap[1,X]|/\sqrt X>0`$ throughout. Otherwise all the claims follow directly, including the first claim since there $`m=O(L)`$.

Pass to a subsequence so the measures
```math
\frac1{\sqrt L}\sum_{b\in B}\delta_{b/L}
```
converge weakly on bounded intervals to a measure $`f(t)\,dt`$ on $`[0,\infty)`$. Indeed, by the [collision lemma](collision-count.md) the whole modular set, repeated in every period, converges under the same normalization to Lebesgue measure. Compactness on bounded intervals and a diagonal subsequence suffice. Thus $`0\le f\le1`$. Further,
```math
\sum_{j\ge0} f(t+j)\le1\qquad\text{for almost every }0\lt t<1.
\tag{1}
```
For two fixed distinct periods at most one residue can be kept in both. Otherwise a nonzero difference, a multiple of $`L`$, would occur twice in $`A`$. Apply this to finitely many periods, restrict to any subinterval of the unit interval and pass to the limit. Then take the number of periods to infinity.

The key additional constraint is
```math
f(x)+f(y)+f(x+y)\le2\qquad\text{for almost every }x,y>0.
\tag{2}
```

Here is the averaging argument in detail. Write $`\lambda`$ for the representative of a residue of $`S`$ divided by $`L`$, in $`[0,1)`$. We use [the lemma](collision-count.md) for an arbitrarily large **fixed** number $`k`$ of distinct early points $`a\in A`$ outside $`S`$ modulo $`L`$. On a further subsequence we have modular triples
```math
X+Y=Z+a\pmod L,\qquad X,Y,Z\in S.
```
There is one such triple at each first entry, up to bounded exceptions. It is symmetric in the two positive entries. The following data become equidistributed on the indicated cubes, with counting measures divided by $`\sqrt L`$.

* For one point $`a`$, the pair $`(\lambda X,\lambda Y)`$ fills the unit square.
* For distinct points $`a,b`$, pairs of triples sharing $`X`$ give the uniform law on the unit cube for $`(\lambda X,\lambda Y_a,\lambda Y_b)`$.
* For distinct points $`a,b`$, pairs of triples sharing $`Z`$ give the uniform law on the unit cube for $`(\lambda Z,\lambda X_a,\lambda X_b)`$. Count **all** choices of first entries above a fixed third entry. For one point there are at most two choices.

A further subsequence may depend on $`k`$. The limiting profile does not.

For a rectangle or polygon indicator test $`H(u,v)`$ on the square, at each common first entry take the average of $`H(\lambda X,\lambda Y_a)`$ over the $`k`$ points. Its mean square distance from $`\int_0^1 H(\lambda X,v)\,dv`$, with counting measure divided by $`\sqrt L`$, is $`O_H(1/k)+o(1)`$. For the tests below the marginal is piecewise continuous. Indeed the off-diagonal terms in the square tend to zero by the cube law after centering, and the diagonal terms are bounded. The same argument works at the third entry, averaging
```math
\sum_{X_a\text{ above }Z} H(\lambda Z,\lambda X_a)
```
over the $`k`$ points. Center the **sum** at $`\int_0^1 H(\lambda Z,v)\,dv`$. Here the two-coordinate law at $`Z`$ follows from the first square law by $`\lambda Z=\{\lambda X+\lambda Y-a/L\}`$, where braces denote fractional part. This verifies the linear terms in the centered square even when the number of preimages varies. The diagonal terms are bounded since the degree is at most two. In particular both averages can be tested against arbitrary zero-one masks at the common entry at a cost $`O_H(k^{-1/2})+o(1)`$ by Cauchy–Schwarz.

To apply these statements, use a rectangle $`R`$ in the positive quadrant whose closure misses the lines where one of $`x,y,x+y`$ is an integer. Lift the first two coordinates of a triple to the prescribed periods in $`R`$. If they are $`x,y`$ in scaled units, lift the third to $`x+y-a/L`$. For large $`L`$ this is in the fixed period of $`x+y`$. The rectangle condition is an indicator test on the first two labels. In the coordinates of the third and first entries it is the corresponding indicator under $`(z,x)\mapsto(x,z-x)`$, with periods fixed. Omitting the shifts of size $`a/L`$ in this test costs $`o(1)`$ by the square law and the zero area of the boundary, for each fixed $`k`$.

At most two entries in each lifted triple belong to $`A`$. Otherwise they give an integer pair-sum collision with $`a`$, and the first two entries cannot be $`a`$ since its residue is outside $`S`$. Average this bound over the triples and then over the $`k`$ points. Use the masks of actual membership in $`A`$ at each of the three positions. The mean square estimates and weak profile convergence give
```math
\iint_R \big(f(x)+f(y)+f(x+y)\big)\,dx\,dy
\le 2|R|+O_R(k^{-1/2}).
```
The substitution at the third entry has Jacobian of absolute value one. Let $`k`$ tend to infinity and differentiate over rectangles. The excluded countable union of lines is null. This proves (2).

## 2. A shifted interval

More generally take an interval $`[s,s+t]`$ in the scaled coordinates, $`s\ge0`$, $`0<t\le1`$. When $`s<t`$, set $`r=t-s`$ and $`h(a)=1-f(s+a)`$ on $`[0,t]`$. Equation (2) says that
```math
h(u)+h(v)+h(s+u+v)\ge1\qquad(u,v\ge0,\ u+v\le r)
```
almost everywhere. Integrate with weight $`u+v`$. The right side integrates to $`r^3/3`$. The weight on $`h(a)`$ on the left is
```math
(r^2-a^2)_+ + (a-s)_+^2\le r^2,
```
since $`a\le t=s+r`$. Thus
```math
\int_s^{s+t}f\le t-\frac{(t-s)_+}{3},
```
also true trivially if $`s\ge t`$. This proves the first estimate at $`t=1`$. In general the right side divided by $`\sqrt{s+t}`$ is at most $`\sqrt{t/2}`$. For $`s\le t`$ this is the elementary inequality $`2(2t+s)^2\le9t(s+t)`$.

These subsequential bounds hold also for moving endpoints converging to fixed scaled positions because the limiting measures have no atoms. When the right endpoint divided by $`L`$ tends to infinity, a single period has only $`(1+o(1))\sqrt L`$ elements. For $`X=o(L)`$ and $`X/\sqrt L\to\infty`$, use the following elementary bound. Every nontrivial unnormalized Fourier coefficient of $`1_S`$ is $`O(L^{1/4})`$. Indeed its squared modulus is at most $`|S|+1+L-1-|S|(|S|-1)`$ since the nonzero differences are distinct and the complete character sum vanishes. Here $`|S|=\sqrt L+O(1)`$. For $`J=\{-\lceil X\rceil,\ldots,\lceil X\rceil\}`$ modulo $`L`$, the convolution $`1_J*1_{-J}`$ is at least $`X`$ on $`[1,X]`$. Fourier inversion and Parseval thus give
```math
|B\cap[1,X]|\le
\frac1X\left(\frac{|S||J|^2}{L}+O(L^{1/4}|J|)\right)
=O(X/\sqrt L+L^{1/4})=o(\sqrt X).
```
This also handles this range in Section 3. The proof does not control very short windows $`X=O(\sqrt L)`$.

Sharpness for a full shifted period follows from the classical gap construction. Having constructed a finite Sidon set up to $`N`$, choose a period $`L`$ arbitrarily large relative to $`N`$, and take its translate into $`[L,2L)`$. Omit the last $`N+1`$ possible positions. Mixed sums then lie strictly below new-new sums, and above old-old sums. For each nonzero old difference there is at most one pair to remove among the new points. We lose $`O(N^2+1)`$ points and keep $`(1-o(1))\sqrt L`$ on taking $`L`$ sufficiently large each time. The union is Sidon.

## 3. Different lifts for different elements

Suppose $`X/L\to w\in(0,\infty)`$. For $`w\le1`$ use Section 2 and for $`w\ge2`$ use (1). It remains to treat $`1<w<2`$. Put $`r=2-w`$, $`m=w-1=1-r`$. Define
```math
F(p)=f(p),\qquad
G(p)=\begin{cases}f(1+p)&0\lt p\lt m,\\0&m\lt p<1,\end{cases}
\qquad d(p)=1-F(p)-G(p),\qquad D=\int_0^1 d(p)\,dp.
```
Then $`d\ge0`$ by (1) and $`\int_0^w f=1-D`$.

For almost every $`0<t<r`$ take $`x=1-t`$ in (2). Then $`f(x)=1-d(1-t)`$ and we can integrate over $`0<y<m+t`$. The integral of $`f(y)`$ is $`\int_0^{m+t}F`$, and that of $`f(x+y)`$ is $`\int_{1-t}^1 F+\int_0^m G`$. Collecting terms and writing $`E(t)=\int_{1-t}^1 d`$ gives
```math
t\le (m+t)d(1-t)+D+E(t)-E(r-t)
=\big((m+t)E(t)\big)'+D-E(r-t).
```
Multiply by $`1-t`$ and integrate from zero to $`r`$. The integral of $`(m+t)E(t)`$ from integration by parts cancels the reflected term. Since $`E(r)\le D`$, we get
```math
\frac{r^2}{2}-\frac{r^3}{3}
\le mE(r)+(r-r^2/2)D\le (1-r^2/2)D.
```
In particular
```math
\frac{1-D}{\sqrt{2-r}}
\le\frac{6-6r^2+2r^3}{(6-3r^2)\sqrt{2-r}}
\le\frac{20}{27}.
```
For the last inequality the polynomial $`400(2-r)(6-3r^2)^2-729(6-6r^2+2r^3)^2`$ has positive Bernstein coefficients of degree six on each quarter of $`[0,1]`$. In order the four minima are $`334431/1024,2379/320,1431/16,539991/1024`$. This [exact arithmetic check](check-profile.py) verifies them.

If $`X/L\to\infty`$, the number $`b=|B\cap[1,X]|`$ satisfies
```math
b^2/|S|\le b+2 X/L
```
by Cauchy–Schwarz on the residue counts, since every positive difference divisible by $`L`$ occurs at most once. This gives $`b/\sqrt X\to0`$.

## Sources and checks

[Erdős (1980), p. 99](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11) asks for one infinite set attaining limsup one. [Erdős (1984), p. 16, III.1](https://users.renyi.hu/~p_erdos/1984-11.pdf#page=16) asks for asymptotically dense finite supersets, which would suffice. Extra early terms can be deleted at a cost bounded in terms of the prefix. [Alexeev and Mixon, Conjecture 4](https://arxiv.org/abs/2510.19804) distinguish the infinite question from perfect difference set extension. See the [bounded source search](https://github.com/1337isnot1337/solved-conjectures/issues/61#issuecomment-7637319711) and [scope correction](https://github.com/1337isnot1337/solved-conjectures/issues/61#issuecomment-7637650190). The earlier [recurrence and one-outsider work](../../docs/erdos-kruckeberg-research.md) is used here. The new step is averaging over a growing number of fixed outsiders by controlling pairs of correspondences, including at the entry with a two-valued inverse.

Run `python3 -B check-profile.py` with assertions enabled. It checks the Bernstein certificate over the rationals and the projective formulas over fields of sizes 7, 13, 29, 8, 16 and 32. The 1,824 normalized points surviving the exclusions include class sizes up to four in both characteristics. This is a check of the algebra. The distribution argument uses the cited theorems on curves. Self-checked, with no independent referee or Lean verification.
