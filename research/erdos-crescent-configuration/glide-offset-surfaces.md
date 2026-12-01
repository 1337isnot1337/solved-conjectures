# Polynomial restrictions on reversing motions

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). This cuts down a class of possible mechanisms for the multiplicity histogram; it does not resolve the conjecture.

Let $A$ consist of $n$ planar points with no three collinear and no four concyclic. For a reversing isometry $g$, let $m(g)$ count the points of $A$ mapped back into $A$ and put $W(g)=m(g)(m(g)-1)$. Write $g$ as reflection in the axis of signed offset $h$, followed by a signed glide $s$ along that axis. Offsets are measured from any chosen origin. Changing the orientation of the axis changes both signs.

**Proposition.** For any nonzero real polynomial $F(s,h)$ of fixed degree, the total weight of the reversing isometries that satisfy $F(s,h)=0$ for either choice of orientation is $o(n^3)$, uniformly in the polynomial and origin. In particular a fixed number of exact glide lengths, or any fixed-degree algebraic relation between glide and offset, cannot explain a positive fraction of the equal-length ordered segment pairs of a large crescent.

## 1. Fourth moment in the reversing coset

For a distance class with $k$ directed segments, use the direct isometries $B$ taking one directed reference segment onto its members. Let $H$ be reflection in the reference segment's line. The reversing isometries doing the same are precisely $BH$. For a reversing $g$, let $R(g)$ count the directed segments in this class that $g$ sends back to the class. Thus $R(g)$ counts pairs $x,y$ in $B$ with $g=xHy^{-1}$. If $xHy^{-1}=uHv^{-1}$, then $u^{-1}x=H(v^{-1}y)H$. Let $D(a)$ count the representations of $a$ as $u^{-1}x$ with $u,x$ in $B$. Cauchy–Schwarz and the bijection of conjugation by $H$ give
~~~math
\sum_g R(g)^2=\sum_a D(a)D(HaH)\le \sum_a D(a)^2 .
~~~
The last sum also equals the direct multiplicative energy: $xy^{-1}=uv^{-1}$ is equivalent to $u^{-1}x=v^{-1}y$. It is $o(k^3)$ uniformly by the [direct group argument](README.md#exact-energy-and-a-superlinear-number-of-rotation-centers). Weighted Cauchy–Schwarz across classes, with $`k\le3n`$ and the sum of the $k$ equal to $n(n-1)$, now gives $`M_4^-=\sum_{g\ {\rm reversing}}W(g)^2=o(n^5)`$. To see the summation explicitly, the bound is the product of the sum of the $k$ and the sum over classes of $(\sum_g R(g)^2)/k$; the latter is $o(n^3)$ by splitting at a fixed $k$ threshold and using uniformity above the threshold. Each pair of equal-length directed segments has exactly one reversing map as well as one direct map, so the reversing total for a crescent is also $`4\sum_{j=1}^{n-1}j^2`$.

## 2. Each matching constraint traces an ellipse or segment

Choose the oriented axis direction $`u=(\cos\phi,\sin\phi)`$ and unit normal $`v=(-\sin\phi,\cos\phi)`$. The reflection axis is $`z\cdot v=h`$. For an ordered match $`p\mapsto q`$, the necessary and sufficient equations are
~~~math
s=(q-p)\cdot u,\qquad h=(p+q)\cdot v/2 .
~~~
Thus as $\phi$ varies, $(s,h)$ is a linear image of the unit circle. For a polynomial of degree $D$, its restriction to this parametrization is trigonometric of degree at most $D$. If it is not identically zero there are at most $2D$ roots per period, as multiplication by $`e^{iD\phi}`$ gives an ordinary polynomial in $e^{i\phi}$ of degree at most $2D$.

The linear map is singular only if $`(q-p)\cdot(p+q)=0`$, since the two rows are the displacement and a quarter-turn of the midpoint vector. This is equality of the endpoint radii from the chosen origin. There are at most $3n$ such ordered pairs, **including** the $n$ diagonal pairs, because each positive-radius circle has at most three points. If the map is nonsingular, the image is a nondegenerate ellipse with an irreducible quadratic equation. When the restriction vanishes identically, that quadratic divides $F$ (e.g. by Bézout, as there are infinitely many common points). There can be at most $D/2$ distinct such ellipse factors. For any one ellipse its maximum absolute $s$ equals $|q-p|$ and is positive; therefore all ordered pairs giving precisely this ellipse belong to one nonzero distance class. This accounts for at most $3n$ pairs per ellipse, by the same circle cap at every pin. In total there are at most $`3n(1+D/2)`$ ordered pairs on whose full parameter curve $F$ vanishes.

## 3. Counting both kinds of matched pairs

Count oriented calibrations $(\phi,s,h)$; this only increases the desired weight. At an admitted isometry let $a$ be the number of matched pairs whose restrictions are not identically zero, and $b$ the number whose restrictions are. Sum of $a$ over all admitted oriented isometries is at most $2Dn^2$. On the range $`2\le m\le T`$, the weight not counted by $b(b-1)$ is $`a(a-1+2b)\le2Ta`$. The sum of $b(b-1)$ over all admitted calibrations is $`O((D+1)^2n^2)`$: two distinct matched pairs with distinct source points prescribe at most one reversing isometry, which has at most two oriented descriptions. Pairs with the same source point cannot occur at one isometry. For $`m>T`$, weight is at most $`2M_4^-/T^2`$ in aggregate, as each motion occurs at most twice and its weight is at least $T^2$ for integer $T$.

Combine the three bounds to obtain
~~~math
O((D+1)^2n^2)+4DTn^2+2M_4^-/T^2 .
~~~
First take $T$ equal to the integer part of $\epsilon n$ for fixed positive $\epsilon$ and let $n$ grow. Then let $\epsilon$ decrease to zero. This proves the asserted uniform saving for fixed $D$. Neither the ellipse decomposition nor the rich-motion bound uses the crescent histogram; the histogram matters in supplying cubic total weight.

## Limits of the route

For ordinary reflections, an independent stronger rate follows from [Lund–Petridis's bisector-energy bound](https://arxiv.org/abs/1810.00765), with the diagonal matches handled using at most two points per axis. The argument here also controls nonzero glides, with no assumption about the ratio between glide length and the point-set diameter. It does not say that most motions lie on a bounded-degree relation. In particular, a diffuse cloud of glide/offset values, each supported by a low-overlap isometry, is still consistent with these estimates. The next requirement is an incidence saving for that cloud or a new reason that the full histogram forces concentration in a small family of relations.

[Exact checker](verify_glides.py): 100 inventories passed for the reversing-coset identity, matching weights, and signed-axis equations.
