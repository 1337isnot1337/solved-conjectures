# Exact diameters for simplex cells in even dimensions

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/2498>.
OpenAI Codex developed this argument for Cinna Davis's project.
This is a partial result. On 27 December 2026 a second Codex session
checked the proof and flagged two factors of two in the bounds on
half the squared distance, corrected below.

## A criterion in dimension four

Let $`X\subset\mathbb R^4`$ have diameter one. Suppose there are five
vertices of a regular simplex of edge

```math
a\ge a_*=\frac{\sqrt{130}-3\sqrt2}{8},\qquad a\le1,
```

each within distance one of every point of $`X`$. The vertices need
not lie in $`X`$. Then $`X`$ splits into at most five parts of
diameter strictly below one. The conclusion even holds for
$`a\ge a_*-\delta`$ with some absolute $`\delta>0`$, and the amount
of decrease can be chosen uniformly. The squared circumradius
of the simplex at the displayed threshold is
$`(37-3\sqrt{65})/40`$. No bound on the circumradius of $`X`$
is assumed.

We will prove this using an exact formula for the diameter of a
closed Voronoi cell in the intersection of unit balls about the
vertices. The formula gives a strict decrease for $`a>a_*`$. At
equality we modify the cells using the diameter of $`X`$ itself.

## Prior work

For edge one in dimension four, Q. Peng and P. Wu found the exact
cell diameter $`(\sqrt{10}-\sqrt2)/2`$ in the section on the regular
Reuleaux simplex of
<https://github.com/zxcipo753/borsuk4d-five-partition/blob/4e60b7ee86e494c807419ed710fb0e77a53510b9/paper/main.tex>.
Their proof uses a finite calculation. For edge one in dimensions
three through eight, the notes at
<https://github.com/Sager611/riemann/blob/d4e7d3f9001c77077997fe668cdd0199edb71ba5/Borsuk/agents/simplex8/proof.md>
give bounds sufficient for Borsuk's partition, using certified
computations and a tie rule at the critical dimension eight.
We use that tie rule and the associated neighbourhood argument
below. The angular calculation follows the simplex argument in
Siyuan Li's
<https://github.com/SatoriYoukai/borsuk-spherical-sets/blob/9b9ad0e050723035298cf29efca17a7ca0974acd/main.tex>.
For tests with nonsymmetric contacts see
<https://github.com/SatoriYoukai/borsuk-large-radius/blob/5311a1549e2a4e29e4a75c3b6560793e44a05c5c/anchors.tex>.

The proof below uses scalar inequalities for the variable edge.
The crucial estimate combines a bound on a common maximum
coordinate with symmetrisation at fixed sum of the two minima.

## 1. Cell theorem

Let $`d\ge2`$, $`n=d+1`$, $`m=d/2`$ and $`q=(m+1)/n`$.
Use Euclidean coordinates on $`\mathbf1^\perp\subset\mathbb R^n`$,
and let $`P`$ be the orthogonal projection onto this space.
For $`0<a\le1`$ put

```math
p_j=\frac{a}{\sqrt2}Pe_j,\qquad
\Omega=\bigcap_{j=1}^n\overline B(p_j,1),\qquad
C_i=\{x\in\Omega:x_i=\max_j x_j\}.
```

The vertices $`p_j`$ have common pairwise distance $`a`$. Define
$`c>0`$ by

```math
mq c^2+\sqrt2\,a q c=1-\frac{n-1}{2n}a^2.
```

**Theorem.** Each $`C_i`$ has diameter at most $`\sqrt d\,c`$.
When $`d`$ is odd the bound is strict. When $`d`$ is even it is
exact, and the pairs attaining it are precisely

```math
x_S=cP\mathbf1_S,\qquad x_T=cP\mathbf1_T,\qquad
|S|=|T|=m+1,\quad S\cap T=\{i\}.
```

For example, at $`a=1`$ we have $`c=\sqrt2/(\sqrt n+1)`$.
In dimension four, substituting $`c=1/2`$ gives
$`4a^2+3\sqrt2\,a-7=0`$. Thus the bound equals one at $`a=a_*`$
and decreases strictly above that edge.

### Angular bound

Within one cell, $`x\cdot y\ge-m|x||y|/(m+1)`$. It suffices to
work on the unit sphere of directions with common maximum index
$`i`$. Minimise the dot product there. If it is negative write it
as $`-\eta`$. There is no antipodal pair in this region, so
$`0<\eta<1`$. Write $`b=x_i`$ and $`b'=y_i`$, both positive.
The coefficients of $`x`$ along the independent generators
$`-Pe_j`$, $`j\ne i`$, are $`b-x_j`$. At every positive coefficient
we can vary it in either direction and renormalise. Stationarity
gives $`y_j=-\eta x_j`$. The analogous condition for $`y`$ gives
$`x_j=-\eta y_j`$, so a coordinate where both coefficients are
positive has both entries zero.

Let $`u,v`$ count indices with a positive coefficient only in
$`x`$, only in $`y`$, respectively. Let $`h`$ count indices with
neither, including $`i`$. Summing coordinates gives
$`u b'=\eta(v+h)b`$ and $`v b=\eta(u+h)b'`$. In particular

```math
\eta^2=\frac{uv}{(v+h)(u+h)}
\le \left(\frac{u+v}{u+v+2h}\right)^2
\le\left(\frac{m}{m+1}\right)^2.
```

Equality requires $`u=v=m`$ and $`h=1`$. In particular each
direction then has just two coordinate values, the larger one on
$`m+1`$ indices, and the two larger-value sets meet exactly in $`i`$.

### Two scalar bounds

Measure coordinates in units of $`c`$ for the rest of this proof.
Put $`\alpha=\sqrt2\,a/c`$. Since $`c`$ decreases with $`a`$,
we have $`0<\alpha\le\sqrt n+1`$. A point $`x`$ with
$`t=-\min_j x_j`$ now satisfies

```math
|x|^2\le w(t),\qquad w(t)=mq+\alpha(q-t).
```

A maximising pair exists. Each endpoint is either zero or on the
outer boundary $`|x|^2=w(t)`$, by strict convexity of squared
distance along the ray from zero to the boundary. An endpoint at
zero cannot attain the claimed bound. In fact if $`|x|^2\ge 2m`$,
then $`|x|^2\le n(n-1)t^2`$ by applying the sum-of-squares bound
to the nonnegative entries of $`x+t\mathbf1`$. Thus
$`t\ge1/\sqrt n`$ and

```math
|x|^2\le mq+(\sqrt n+1)(q-1/\sqrt n)
=m\left(q+\frac{\sqrt n-1}{n}\right)<2m,
```

a contradiction.

For nonzero boundary endpoints $`x,y`$ write $`t,u`$ for the
negatives of their minimum coordinates, and $`k=(t+u)/2`$. If
$`k\ge q`$ the angular bound gives

```math
\frac{|x-y|^2}{2}
\le\left(1+\frac m{m+1}\right)w(k)\le m.
```

Here we used $`|x||y|\le (|x|^2+|y|^2)/2=w(k)`$. Equality requires
$`t=u=q`$ and equality in the angular bound. The description there,
the zero sums and these minima give exactly the pair in the theorem
in scaled coordinates.

Suppose $`k<q`$. The vector $`x+t\mathbf1`$ has nonnegative
entries with sum $`nt`$ and sum of squares $`w(t)+nt^2`$. Its
largest entry, at $`i`$, is at least

```math
L(t)=t+\frac{w(t)}{nt}=t+\frac{H}{t}-B,\qquad
H=\frac{mq+\alpha q}{n},\quad B=\frac{\alpha}{n}.
```

As $`y+u\mathbf1`$ also has a largest entry at $`i`$,

```math
-x\cdot y\le ntu-L(t)L(u).
```

At fixed $`s=t+u`$ the right side increases with $`p=tu`$.
Indeed it equals

```math
(n-1)p+B s+2H-B^2-\frac{H(s^2+H-Bs)}p.
```

Here $`H>B^2/4`$ since $`nq=m+1`$,
$`\alpha\le\sqrt n+1<4(m+1)`$ and $`m>0`$. Thus the upper
bound is largest at $`t=u=k`$. It follows that

```math
\frac{|x-y|^2}{2}\le
G(k)=\left(1-\frac2n\right)w(k)+(n-1)k^2
-\frac{w(k)^2}{n^2 k^2}.
```

We have $`G(q)=mq+nq^2-1=m`$. As $`w(k)>w(q)`$ and $`k<q`$, the last term
is strictly smaller than at $`q`$. Hence

```math
G(q)-G(k)>
(q-k)\left((n-1)q-(1-2/n)(\sqrt n+1)\right)>0.
```

Multiplying the bracket by $`2n`$ gives
$`(n-2)(n-2\sqrt n)+3`$, positive for every integer $`n\ge3`$.

Finally the displayed extremal pairs, when they exist, have
scaled squared norms $`mq`$ and minimum coordinates $`-q`$,
so they are feasible. Their differences have $`2m`$ nonzero
entries each of absolute value one. This proves the theorem.

## 2. Closed covers at equality

Suppose now that $`d`$ is even and $`\sqrt d\,c=1`$. Return to
the original coordinates. We give the details adapting the
dimension-eight tie argument cited above. Let $`K\subset\Omega`$
be compact of diameter at most one.

For a fixed $`i`$ and $`S,T`$ as in the theorem, we first show that
some $`\kappa>0`$ satisfies

```math
|x_S-z|^2\le1-\kappa |z-x_T|
\qquad (z\in C_i).
```

Write $`A=S\setminus\{i\}`$, $`D=T\setminus\{i\}`$,
$`v=z-x_T`$ and $`b=\sum_{j\in A}v_j`$. The active unit balls at
$`x_T`$ have indices in $`A`$. Expanding their inequalities gives
$`2b+\alpha v_j\ge |v|^2/c`$ for each $`j\in A`$. Also
$`v_i\ge v_j`$ for $`j\in D`$. Even with zero in place of
$`|v|^2/c`$ these inequalities force $`b\ge0`$ by summation,
and $`v_i\ge-b/(m+1)`$ by the zero sum of $`v`$. Consequently

```math
(x_S-x_T)\cdot v=c(2b+v_i)>0
```

for nonzero $`v`$ in this closed cone. Indeed equality would
force $`b=v_i=0`$ and then all entries zero. Compactness on
the unit sphere gives a strictly positive lower bound times
$`|v|`$. Expanding the square proves the desired inequality
near $`x_T`$. Elsewhere it follows by compactness and uniqueness
of the farthest point in $`C_i`$ from $`x_S`$. Choose $`\kappa`$
common to the finitely many triples.

Let $`\mathcal S`$ consist of the $`(m+1)`$-subsets $`S`$ for which
$`x_S\in K`$. Assign each such $`S`$ a label $`f(S)\in S`$ whose
cyclic successor modulo $`n`$ lies outside $`S`$. This is possible,
and two sets meeting only in $`i`$ cannot both receive label $`i`$,
as their union contains the successor of $`i`$.

For each $`i`$ start with $`K\cap C_i`$. Remove the open
$`\rho`$-balls about all $`x_S`$ with $`S\in\mathcal S`$,
$`i\in S`$ and $`f(S)\ne i`$. Call the remainder $`A_i`$.
Adjoin to $`A_i`$ all closed $`\rho`$-balls intersected with $`K`$
about those $`x_S`$ with $`f(S)=i`$. These compact sets still
cover $`K`$. They have diameter below one for sufficiently
small $`\rho>0`$.

Indeed no unit pair remains in $`A_i`$ by the cell theorem and
the tie rule. Centres of balls adjoined to the same label have
mutual distances below one for the same reason, giving a uniform
margin for this finite list. For the mixed case let $`f(S)=i`$,
$`y\in K`$ with $`|y-x_S|\le\rho`$, $`z\in A_i`$, and put
$`T=S^c\cup\{i\}`$. If $`x_T\notin K`$, the sharpness inequality
gives a fixed margin for $`|x_S-z|`$ because $`K`$ is compact.
If $`x_T\in K`$, then $`|z-x_T|\ge\rho`$. Using $`|y-x_T|\le1`$,
expand

```math
\begin{aligned}
|y-z|^2
&=|y-x_T|^2+|z-x_S|^2-1-2(y-x_S)\cdot(z-x_T)
\\ &\le 1-(\kappa-2\rho)|z-x_T|<1
\end{aligned}
```

for $`2\rho<\kappa`$. This proves the strict cover, including the
critical dimension eight at edge one.

## 3. Uniformity in dimension four

For arbitrary $`X`$ as in the criterion take its closure, after
placing the simplex in the coordinates used above. In case the
edge exceeds $`a_*`$ the cell theorem suffices. At equality use
Section 2.

If there were no positive uniform constants $`\delta,\varepsilon`$,
we could take edges $`a_j\in[a_*-1/j,1]`$ and compact sets of
diameter at most one in the corresponding intersections, each
admitting no five-piece cover of diameters at most $`1-1/j`$.
Pass to a convergent subsequence of edges and a Hausdorff convergent
subsequence of the sets, which are uniformly bounded. The limit
still has diameter at most one and satisfies the unit ball
constraints for the limiting edge, at least $`a_*`$. Its strict
compact cover can be thickened by a fixed positive amount while
keeping all diameters bounded away from one. That cover works for
all sufficiently late members of the subsequence, a contradiction.
Assigning shared points to just one piece and discarding empty
pieces gives the stated partition.

The argument assumes the existence of the regular anchors. The
unrestricted four-dimensional question remains open.
