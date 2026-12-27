# The maximum number of isosceles triangles in three dimensions

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`I(S)`$ count the unordered triples of distinct, noncollinear points of $`S`$ with at least two equal side lengths. Count each equilateral triangle once. The set $`S`$ itself can have arbitrarily many points on a line. Write $`F_d(n)`$ for the maximum of $`I(S)`$ over all $`n`$-point sets in Euclidean $`d`$-space.

For nonnegative integers put

```math
T(c)=c\left\lfloor\frac{c-1}{2}\right\rfloor
      -\frac{2c}{3}\mathbf 1_{c\equiv3\pmod6},
\qquad
J(m)=m+\left\lfloor\frac m2\right\rfloor .
```

**Theorem.** For all sufficiently large $`n`$,

```math
F_3(n)=\max_{c+m=n}
\left\{m\binom c2+cJ(m)+T(c)\right\}. \tag{1}
```

The maximum is over nonnegative integers. Every extremizer lies on a circle and its axis, the line through the center perpendicular to the plane of the circle. The center is absent. More generally, if $`I(S)\ge (2/27-o(1))n^3`$ along a sequence with $`n\to\infty`$, some circle contains $`(2/3+o(1))n`$ points and its axis contains $`(1/3+o(1))n`$ points.

Erdős asked the maximum question in 1957, p. 89, <https://users.renyi.hu/~p_erdos/1957-03.pdf#page=5>. Erdős and Purdy asked it in 1971, §4, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their 1975 construction puts $`\lfloor 2n/3\rfloor`$ points on a circle and the rest on its axis away from the center. Each pair on the circle and each axial point give a triangle, establishing the first term of (1) and hence $`2n^3/27-O(n^2)`$. See Theorem 2, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=6>.

We first prove that near this density almost all the points must have this arrangement. We then remove all exceptions in an extremizer and choose the axial heights and circular angles to attain the other two terms simultaneously.

## 1. Concentration on a circle and its axis

For each $`x\in S`$ take the spheres about $`x`$ at the distinct positive distances to points of $`S`$. Write $`b`$ for the population of a sphere. The sum of $`\binom b2`$ over these spheres and apices bounds $`I(S)`$ from above. It counts an equilateral triangle three times and includes collinear triples with the apex at the midpoint.

Fix $`0\lt\epsilon\lt1/10`$ and set $`\eta=\epsilon^4/100`$. Call a circle large if it contains at least $`\eta n`$ points. There are $`O_\epsilon(1)`$ large circles, since a triple on one determines it uniquely. Let $`U`$ consist of the points on none of them.

Only $`O_\epsilon(1)`$ distinct spheres contain at least $`\epsilon n`$ points of $`U`$. Indeed, three distinct spheres intersect in at most two points or in a circle. This follows by intersecting the first two and then cutting the resulting circle, if any, by the third. Either way their intersection contains at most $`\eta n`$ points of $`U`$ for large $`n`$. Suppose we had $`k=\lceil10/\epsilon\rceil`$ spheres with the required populations. The numbers of these spheres incident with each point of $`U`$, padded with zeros to $`n`$ entries, have average at least 10. By discrete convexity of $`t\mapsto\binom t3`$ on nonnegative integers, the sum of the common populations in $`U`$ over sphere triples is at least $`\binom{10}3 n=120n`$. The upper bound $`\binom k3\eta n`$ is smaller.

Also, only $`O_\epsilon(1)`$ spheres contain two distinct large circles. Two different spheres cannot both contain the same two circles. Omit the centers of these two exceptional families of spheres as apices, at cost $`O_\epsilon(n^2)`$ in the upper bound. Each remaining sphere contains at most one large circle and meets every other large circle in at most two points. If $`u`$ counts the points on the contained large circle, or is zero when there is none, then

```math
0\le b-u\le\epsilon n+O_\epsilon(1),
\qquad
b^2\le u^2+2b\big(\epsilon n+O_\epsilon(1)\big).
```

For each apex the populations $`b`$ sum to $`n-1`$. A sphere containing a given circle must have its center on the axis of that circle, and there is just one such sphere per center. Group the large circles $`C_{ji}`$ by their distinct axes $`L_j`$. Define

```math
a_j=\frac{|S\cap L_j|}{n},\qquad
b_{ji}=\frac{|S\cap C_{ji}|}{n},\qquad
b_j=\sum_i b_{ji},\qquad w_j=a_j+b_j.
```

Any two distinct objects among the axes and circles meet in at most two points. Summing the sphere bound and accounting for these overlaps gives

```math
\frac{I(S)}{n^3}\le
\frac12\sum_j a_j\sum_i b_{ji}^2+\epsilon+O_\epsilon(1/n),
\qquad
\sum_j w_j\le1+O_\epsilon(1/n).
```

For each group,

```math
\frac12a_j\sum_i b_{ji}^2\le\frac12a_j b_j^2\le\frac{2}{27}w_j^3.
```

For $`w_j>0`$ the last maximum occurs only at $`a_j=w_j/3`$, by maximizing $`t(1-t)^2/2`$ on $`[0,1]`$. This proves the leading upper bound by taking $`n\to\infty`$ and then $`\epsilon\to0`$.

Along a sequence attaining the leading bound, decrease $`\epsilon`$ to zero in steps slowly enough that all preceding error terms vanish. Since $`\sum_jw_j^3\le(\max_j w_j)^2\sum_jw_j`$, one group has weight $`1-o(1)`$. The others contribute $`o(1)`$, so both bounds in the last display are asymptotically equalities in that group. Thus $`a_j\to1/3`$, $`b_j\to2/3`$, and $`\sum_i b_{ji}^2\le b_j\max_i b_{ji}`$ forces a single circle to carry $`(2/3+o(1))n`$ points. This proves the stated concentration.

## 2. Removing the exceptions

Consider a sequence of extremizers. By a similarity make the circle from §1 the horizontal unit circle $`C`$ at height zero and its axis the vertical line $`L`$. Suppose there is a point $`z\in S\setminus(C\cup L)`$.

Only $`O(n)`$ pairs from $`S\cap C`$ make a counted triangle with $`z`$. For apex $`z`$, fix one circle point. The required sphere about $`z`$ meets $`C`$ in at most two points since $`z\notin L`$. For apex on $`C`$, fix that apex and use the sphere through $`z`$ about it. The same bound holds for pairs from $`S\cap L`$, since any sphere meets $`L`$ at most twice.

For a mixed pair $`u\in C`$, $`v=(0,0,t)\in L`$, fix $`u`$. With apex $`z`$ or $`u`$ there are at most two choices of $`t`$ for each apex. With apex $`v`$ the equation is

```math
\|z\|^2-2tz_3=1.
```

It has at most one solution, since an identity would put $`z`$ on $`C`$. Pairs involving another point outside $`C\cup L`$ number $`o(n^2)`$. Thus $`z`$ belongs to only $`o(n^2)`$ counted triangles.

Move $`z`$ to any unused **noncentral** point of $`L`$. Every pair on $`C`$ now gives a noncollinear isosceles triangle through it, a gain of $`(2/9+o(1))n^2`$ after subtracting the old count. This contradicts extremality. Consequently every sufficiently large extremizer lies on the circle and axis.

## 3. Axial pairs

**Axial lemma.** For a unit circle and a set $`A`$ of $`m`$ axial heights measured from its center, a fixed circle point makes an isosceles triangle with at most $`J(m)`$ unordered pairs of heights. If $`0\in A`$, the bound drops by at least one. For every $`m\ge4`$, one set of nonzero heights gives $`J(m)`$ pairs simultaneously for every circle point.

Indeed, for distinct heights $`x,y`$ the lengths are $`\sqrt{1+x^2},\sqrt{1+y^2},|x-y|`$. The three points are noncollinear. Equating two lengths gives precisely the alternatives

```math
x=-y,\qquad x=f(y),\qquad y=f(x),
\qquad f(y)=\frac{y-1/y}{2}\quad(y\ne0).
```

The map $`f`$ is the predecessor in Swanepoel's study of favourite distances on a circle and its axis, called a suspension. See <https://arxiv.org/pdf/1907.08402#page=2> and <https://arxiv.org/pdf/1907.08402#page=3>. There are at most $`\lfloor m/2\rfloor`$ opposite pairs and at most one arrow $`y\mapsto f(y)`$ within $`A`$ for each nonzero $`y\in A`$. This proves both upper bounds.

To attain the sum, we need every arrow to give a different unordered pair, disjoint from the list of opposite pairs. Start with

```math
A_4=\{\cot(j\pi/5):1\le j\le4\}.
```

Opposite heights have indices $`j,5-j`$. By $`f(\cot\theta)=\cot(2\theta)`$ the arrows cycle through indices $`1,2,4,3,1`$. No arrow joins opposite heights and none is reversed.

Given a symmetric set constructed so far, every old point maps into the set. Each target $`x`$ has two distinct nonzero preimages $`x\pm\sqrt{x^2+1}`$, and different targets have disjoint preimages. Hence some preimage $`y`$ lies outside the set. Adjoin $`y,-y`$ together. Both map to old points since $`f`$ is odd, and no old point maps to either. Their two arrows give new and distinct unordered pairs, neither an opposite pair. This increases the number of opposite pairs by one. To finish at odd size, adjoin just one new preimage in the last step. This proves the lemma.

## 4. Triangles on a circle

**Circle lemma.** The maximum number of counted triangles on $`c`$ points of one circle is $`T(c)`$.

Measure angles in turns, so the circular set is $`B\subset\mathbb R/\mathbb Z`$. For $`x\in B`$ define

```math
R_x(y)=2x-y,\qquad
\delta_x=|B\setminus R_x(B)|,\qquad
h_x=\mathbf 1_{x+1/2\in B}.
```

Two distinct points have equal chord lengths to $`x`$ precisely when $`R_x`$ interchanges them. Of the $`c-\delta_x`$ points in $`B\cap R_x(B)`$, exactly $`1+h_x`$ are fixed. The rest pair off, so $`\delta_x+h_x\equiv c-1\pmod2`$. Each equilateral triple contributes three apices. With $`E(B)`$ the number of such triples, we get

```math
I(B)=\binom c2-\frac12\sum_{x\in B}(\delta_x+h_x)-2E(B). \tag{2}
```

The pairing bound is $`c\lfloor(c-1)/2\rfloor`$. For $`c\le2`$ the count is zero. If $`3\nmid c`$ and $`c\ge3`$, the regular polygon attains the pairing bound. All reflections preserve it, every vertex has an antipode exactly when $`c`$ is even, and there is no equilateral triple. If $`6\mid c`$ and $`c>0`$, delete one vertex from a regular $`(c+1)`$-gon. It has no equilateral triple or antipodal pair. Each remaining apex loses one reflection partner because the deleted point was not fixed by its reflection. Thus $`\delta_x=1`$ and the pairing bound is again attained.

Suppose $`c\equiv3\pmod6`$. A regular $`c`$-gon has $`c/3`$ equilateral triples, the orbits under rotation by a third of a turn. Its count is $`T(c)`$. For $`c=3`$ this is one, so take $`c\ge9`$. Any set matching or beating the regular count satisfies

```math
\sum_{x\in B}(\delta_x+h_x)\le4c/3.
```

Each summand is even. Thus at least $`c/3`$ apices have zero summand. Fix one such apex $`x_0`$. The rotations $`R_xR_{x_0}`$ for the zero summands preserve $`B`$ and are distinct, since equal rotations for distinct $`x`$ would require antipodal apices.

Let $`H=\{t:B+t=B\}`$. This finite rotation group has order $`h\ge c/3`$, and $`h\mid c`$ since $`B`$ is a union of its cosets. If $`h\lt c`$, oddness forces $`h=c/3`$. At most $`h`$ summands vanish. At every other apex, parity gives $`\delta_x>0`$, and $`\delta_x`$ is a multiple of $`h`$ because both $`B`$ and $`R_x(B)`$ are unions of $`H`$-cosets. The sum is at least $`(2c/3)(c/3)>4c/3`$, a contradiction. Hence $`h=c`$. A finite subgroup of order $`c`$ in $`\mathbb R/\mathbb Z`$ consists of the multiples of $`1/c`$, so $`B`$ itself is a regular polygon. This proves the circle lemma.

## 5. The maximum

For $`c`$ circle points and $`m`$ axial points, scale to radius one. Three axial points are collinear. One axial point with two circle points gives at most $`m\binom c2`$ triangles in total, with equality whenever the center is absent. The remaining two types contribute at most $`cJ(m)`$ and $`T(c)`$ by §§3–4. For $`m\ge4`$ the constructions attain all three terms together. In particular, a large extremizer cannot contain the center, since that would cost at least one axial pair per circle point.

Uniformly over all nonnegative $`c+m=n`$, the expression in (1) is $`mc^2/2+O(n^2)`$. Since $`t^2(1-t)/2`$ has a unique maximum on $`[0,1]`$ at $`2/3`$, every maximizing split has $`c/n\to2/3`$, $`m/n\to1/3`$. Thus the formal maximum always uses $`m\ge4`$ for large $`n`$. Sections 1–2 give the upper bound for arbitrary extremizers, proving (1).

If collinear midpoint triples are also counted, their number is at most $`\binom n2`$, because the endpoints determine the midpoint. The leading term and concentration persist, but (1) then undercounts for all large $`n`$. In §3 the first added preimage and the old preimage of the same target have that target as their midpoint. This axial triple adds at least one to the count in an attaining construction.

The higher-dimensional proof and the treatment of the alternative convention are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/DIMENSIONS.md>.
