# Isosceles triangles in every fixed dimension at least three

OpenAI Codex and Cinna Davis · 26 December 2026

## The formulas

Let $`F_d(n)`$ be the maximum, over sets of $`n`$ distinct points of $`\mathbb R^d`$, of the number $`I(S)`$ of unordered noncollinear triples with at least two equal side lengths. Count each equilateral triangle once. The input may contain collinear points.

Fix $`d\ge3`$. Write $`p=\lfloor d/2\rfloor`$ and $`s=c_1+\cdots+c_p`$. All sizes are nonnegative integers, and $`\binom uk=0`$ for $`u\lt k`$. Define

```math
\begin{aligned}
J(m)&=m+\lfloor m/2\rfloor,
\\ T(c)&=c\lfloor(c-1)/2\rfloor-\tfrac{2c}{3}\mathbf 1_{c\equiv3\pmod6},
\\ B(c)&=\binom c3-T(c),\qquad
B_0(c)=B(c)+\mathbf 1_{c\equiv2\pmod6}.
\end{aligned}
```

**Theorem.** For all sufficiently large $`n`$ depending on $`d`$, the following formulas and descriptions of the support hold.

**Even dimension** $`d=2p`$, $`p\ge2`$.

```math
F_{2p}(n)=\binom n3-\min_{s=n-1}\sum_{i=1}^p B_0(c_i). \tag{3}
```

Every extremizer consists of the common center and points on $`p`$ equal-radius circles in mutually orthogonal two-dimensional planes through that center. Each circle contains $`(1/p+o(1))n`$ points.

**Odd dimension** $`d=2p+1`$, $`p\ge1`$.

```math
F_{2p+1}(n)=\binom n3-
\min_{s+m=n}\left\{
\sum_{i=1}^p B(c_i)+\binom m3+
s\left(\binom m2-J(m)\right)
\right\}. \tag{4}
```

Every extremizer lies on such circles and their common perpendicular line through the center. The center is absent. Put $`\alpha=2p^2/(2p^2+1)`$. Each circle contains $`(\alpha/p+o(1))n`$ points and the line contains $`(1-\alpha+o(1))n`$. At $`p=1`$, splitting all triples by their number of axial points reduces (4) to (1) in the three-dimensional proof.

The limiting fractions of all triples counted are $`1-p^{-2}`$ in even dimension and $`\alpha^2`$ in odd dimension. We first prove these bounds and recover the circles from near equality. A point replacement then forces exact containment. The last step counts the triples lost on each circle and on the line.

Only two local counts from the three-dimensional proof are needed. The axial lemma gives the bound $`J(m)`$, its strict loss at height zero and simultaneous attainment for $`m\ge4`$, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/PROOF.md#3-axial-pairs>. The circle lemma gives $`T(c)`$ and the reflection identity (2), <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/PROOF.md#4-triangles-on-a-circle>.

## 1. Reducing equal distances to identities

Draw three points independently and uniformly from $`S`$, with replacement. Call the draw good when it gives a counted triangle and bad otherwise. Its probability of being good is $`6I(S)/n^3`$, also for equilateral triangles. In the proof of the limiting bound all asymptotics are for fixed $`d`$.

Lift $`x`$ to $`(x,\|x\|^2)`$ in $`\mathbb R^{d+1}`$. Fix $`0\lt\epsilon\lt1/4`$. We partition all but at most $`(d+2)\epsilon n`$ points into parts of size at least $`\gamma n`$, for some $`\gamma=\gamma(d,\epsilon)>0`$, such that every affine hyperplane of the lift space contains either a whole lifted part or at most an $`\epsilon`$ fraction of it.

Start a node with $`N`$ points. While its remainder has at least $`\epsilon N`$ points, look for a hyperplane taking more than an $`\epsilon`$ fraction of the remainder but missing at least one point of it. If none exists, keep the remainder as a part. Otherwise remove the intersection and process it in a child node. Discard a remainder smaller than $`\epsilon N`$. Every child has size at least $`\epsilon^2 N`$ and smaller lifted affine dimension than its parent. Thus there are at most $`d+2`$ levels, the losses at each level total at most $`\epsilon n`$, and $`\gamma=\epsilon^{2(d+1)+1}`$ suffices. Let $`\epsilon`$ tend to zero sufficiently slowly that $`\gamma n\to\infty`$. Restricting the sample to the retained points changes each event probability by $`o(1)`$. Give each part its share of these retained points as weight.

For a part $`i`$ let $`U_i`$ be the span of its point differences before lifting. Call the part spherical if it lies on some sphere. A spherical part has $`\dim U_i\ge2`$ since it has at least three points. Any other part has $`\dim U_i\ge1`$.

Fix the three part indices, allowing repeats. Unless

```math
\|x-y\|^2=\|x-z\|^2
```

holds identically on the product of the parts, its conditional probability is at most $`2\epsilon`$. Indeed, for fixed $`x`$ a squared distance is affine on the lift of a base point. If either base distance is nonconstant on its part, all its atoms have mass at most $`\epsilon`$. Condition on the other base point. If both are constant they either agree everywhere or never agree. Finally, if the identity fails somewhere, fix witnesses $`y,z`$ to a failure. Then $`y\ne z`$, and the displayed equality for those witnesses is affine in $`x`$ and fails somewhere on the apex part. At most an $`\epsilon`$ fraction of the apices can therefore give agreement for *all* base pairs. This proves the bound.

An identity requires both base parts to be spherical, by varying the base points independently for a fixed apex. It also requires $`U_x\perp U_y`$ and $`U_x\perp U_z`$, where subscripts here denote the corresponding parts. Subtracting the equations at $`y,y'`$ and then at $`x,x'`$ gives $`(x-x')\cdot(y-y')=0`$, and likewise for the other base. With no identity at any apex the conditional good probability is at most $`6\epsilon`$.

## 2. The graph of perpendicular directions

On the spherical parts join two indices when their direction spaces are orthogonal. There are no loops and every clique has size at most $`p`$ by dimension. Let $`a`$ be the spherical weight and $`t=1-a`$. Use the conditional spherical weights for expectations indexed by $`i`$ and the conditional nonspherical weights for those indexed by $`j`$. Omit terms of zero mass.

Write $`q_i`$ for the conditional spherical weight of nonneighbors of $`i`$, including $`i`$. By Motzkin–Straus, <https://doi.org/10.4153/cjm-1965-053-6>, we have $`\mathbb E_i q_i\ge1/p`$. To see this, move all the weight of two nonadjacent vertices to the one with larger weighted neighbor sum. This does not decrease the probability that two independent draws are adjacent, since the contribution incident with these vertices is linear in their weights. Repeat on the positive support until it is a clique. There the nonadjacency probability is the sum of squared weights, at least $`1/p`$.

For three spherical indices an identity needs two edges incident to one apex. If the first index is a nonneighbor of both others, this is impossible. The conditional probability of this particular obstruction is

```math
V=\mathbb E_i q_i^2\ge(\mathbb E_i q_i)^2\ge p^{-2}.
```

With exactly one nonspherical index $`j`$, only it can be apex. Both base directions must be perpendicular to $`U_j`$. Write $`e_j`$ for the conditional spherical weight perpendicular to $`U_j`$. Two or more nonspherical indices preclude an identity.

Let $`H`$ be the **unconditional** probability, under the retained weights, of all remaining index triples with no identity. These are outside the three disjoint obstructions just counted. By §1,

```math
1-\frac{6I(S)}{n^3}
\ge a^3V+3ta^2\mathbb E_j(1-e_j^2)+3t^2a+t^3+H-o(1). \tag{5}
```

Retaining $`H`$ lets us use near equality to recover the positions of the points.

## 3. Optimizing the leading term

In odd dimension drop the terms with $`e_j`$ and $`H`$ and use $`V\ge p^{-2}`$. The lower bound before the error is

```math
g(a)=1-3a^2+(2+p^{-2})a^3.
```

Its derivative is $`3a((2+p^{-2})a-2)`$, so its unique minimum on $`[0,1]`$ is $`1-\alpha^2`$ at $`a=\alpha`$.

In even dimension write $`r=p^{-2}`$. If $`a=0`$ the lower bound is $`1-o(1)`$, and if $`t=0`$ it is at least $`r-o(1)`$. Otherwise set $`e=\max_j e_j`$. For $`1-e^2\ge r`$, (5) gives at least

```math
r+(1-r)(3t^2a+t^3)-o(1).
```

For $`1-e^2\lt r`$, fix a maximizing $`j`$. The spherical parts perpendicular to $`U_j`$ have clique number at most $`p-1`$, as they lie in a direction space of dimension at most $`2p-1`$. Restrict the obstruction defining $`V`$ to three draws in this neighborhood and apply §2 with its normalized weights. Then

```math
V\ge\frac{e^3}{(p-1)^2}
\ge\frac{(1-r)^2}{(p-1)^2}
=\frac{(p+1)^2}{p^4}=:K.
```

Now (5) is at least $`1-3a^2+(2+K)a^3-o(1)`$. The minimum before the error is $`1-4/(2+K)^2>r`$. Indeed

```math
K>\frac1{p^2-1}
>2\left((1-r)^{-1/2}-1\right).
```

The first inequality follows from $`(p+1)^2(p^2-1)-p^4=2p^3-2p-1>0`$. For the second, the difference is $`((1-r)^{-1/2}-1)^2`$.

To attain the limiting bounds, take $`p`$ equal-radius circles centered at the origin in mutually perpendicular planes. This uses the construction of Lenz and its extension by Erdős for repeated distances, <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=2>. In even dimension distribute all points as equally as possible on the circles. In odd dimension distribute $`\lfloor\alpha n\rfloor`$ that way and put the rest on the common perpendicular line away from the origin, extending the circle and axis example of Erdős and Purdy.

Every triple on more than one circle with no line point is good. So is every triple with two circle points and a nonzero line point. Indeed the cross distances between circles are constant, and any line point is equidistant from the circles. Two distinct points on one circle span a line in its plane, while nonzero points in different summands of an orthogonal decomposition are linearly independent. Thus none of these triples is collinear. The fraction supplied by these types alone tends to $`a^3(1-p^{-2})+3(1-a)a^2`$ at $`a=1`$ or $`a=\alpha`$, respectively. These are the claimed limits.

For any sequence attaining its limiting bound we therefore have $`a\to1`$ in even dimension (the case $`1-e^2\lt r`$ has a fixed gap) and $`a\to\alpha`$ in odd dimension. In (5) the terms $`a^3/p^2+3t^2a+t^3`$ now tend to the limiting bad probability. All further nonnegative contributions tend to zero. Hence

```math
H=o(1),\qquad
V=p^{-2}+o(1),\qquad
\mathbb E_i(q_i-1/p)^2=o(1),
```

where the last claim uses $`\mathbb E_i q_i\ge1/p`$. In odd dimension also $`\mathbb E_j(1-e_j^2)=o(1)`$.

## 4. Recovering the planes and the line

All choices of parts in what follows are weighted by their sizes. In odd dimension choose a nonspherical part with $`e_j=1-o(1)`$ and set $`W=U_j`$. Require candidate spherical parts to be perpendicular to $`W`$. In even dimension impose no such condition. In either case also require $`q_i=1/p+o(1)`$, choosing a tolerance tending to zero slowly enough that the eligible conditional spherical mass is $`1-o(1)`$, by §3.

Greedily choose $`p`$ eligible mutually perpendicular directions. After $`k\lt p`$ choices at least $`1-k/p-o(1)`$ conditional mass is still eligible and perpendicular to them all, by the union bound. Dimension forces each chosen direction to be a plane $`P_i`$, and in odd dimension forces $`W`$ to be a line. Together these give an orthogonal decomposition.

Count for a random spherical part how many $`P_i`$ fail to be perpendicular to its direction. The expectation is the sum of the chosen representatives' $`q`$ values, hence $`1+o(1)`$. The count is at least one except possibly on the $`o(1)`$ mass failing perpendicularity to $`W`$ in odd dimension. Consequently all but $`o(1)`$ of the mass have exactly one failure and satisfy the extra condition when imposed. Their directions lie in the single remaining $`P_i`$ and have dimension at least two, so they equal it. The class with direction $`P_i`$ has conditional spherical mass $`1/p+o(1)`$, again from that representative's $`q`$.

In odd dimension any nonspherical direction failing perpendicularity to some $`P_i`$ misses the whole corresponding class in $`e_j`$. Since $`\mathbb E_j(1-e_j^2)=o(1)`$, all but $`o(1)`$ of the nonspherical mass have direction $`W`$. Call these parts the line class.

## 5. Recovering centers and radii

Each spherical part in class $`i`$ spans an affine plane parallel to $`P_i`$. Intersecting that plane with a containing sphere gives a unique circle, determined by three noncollinear points of the part. Write $`v(B)`$ for the projection of its center onto $`P_i`$ for a part $`B`$ of this class. Any point equidistant from all of $`B`$ has projection $`v(B)`$ on $`P_i`$, by orthogonal projection into its affine plane. A part in another class, including the line class, has a single point projection on $`P_i`$.

Every fixed pattern of classes used below has probability bounded away from zero. For the pattern $`i,i,j`$ with distinct circle classes $`i,j`$, the first index is adjacent to the third. Thus it is outside the obstructions of §2. Only the third part can be apex of an identity, since two parts with the same plane direction are nonadjacent. As $`H=o(1)`$, this identity holds with conditional probability $`1-o(1)`$ for independent part choices from those classes. In odd dimension the same holds with the line class as apex and **any** two circle classes as bases, since both directions are perpendicular to $`W`$ and only the nonspherical part can be apex.

It follows that the projection $`v(B)`$ of a random class $`i`$ center and the point projection of an independent part from any other class agree with probability $`1-o(1)`$. In odd dimension this includes the line class even for $`p=1`$. Two independent discrete variables agreeing with this probability each have an atom of mass $`1-o(1)`$, since agreement is bounded by either largest atom. These atoms must coincide. For each $`i`$ we thus get one value $`v_i`$, common to every comparison because the first variable has the same distribution. Translate by $`-\sum_i v_i`$. Discarding $`o(1)`$ mass suffices to make all these projection conclusions exact, as $`p`$ is fixed.

In even dimension each remaining class $`i`$ part now lies on a circle in $`P_i`$ centered at zero. Compare two independent parts from $`i`$ using a third part from any $`j\ne i`$ as apex. For any apex $`x`$ the squared distances to these parts have the form $`\|x\|^2+\rho^2`$ with their respective radii $`\rho`$. The identity forces equal radii, so each class concentrates on one circle by the same agreement argument. There can be at most two different radii among these $`p`$ circles. Three distinct radii would give three distinct squared cross distances, the three pairwise sums of their squares. That pattern of classes lies outside the obstructions and would contribute positive limiting mass to $`H`$ along any subsequence where it occurred.

In odd dimension all remaining line parts lie on $`W`$. Use a unit coordinate along $`W`$. Each remaining circle part has center at some height $`h`$ on $`W`$ and radius $`\rho>0`$. Its squared distance from an apex at height $`u`$ is

```math
(u-h)^2+\rho^2.
```

For independent circle parts and a line part the identity holds with probability $`1-o(1)`$. It holds at two distinct heights of that line part, so equality of these quadratics forces both $`h`$ and $`\rho`$ to agree. Thus a single pair $`(h,\rho)`$ carries all but $`o(1)`$ of the spherical mass. Move the origin to height $`h`$.

We have proved concentration on actual circles and, in odd dimension, a line. The discarded points throughout number $`o(n)`$. The proportions are those in the theorem. In even dimension this argument allows two radii, and examples with two radii and balanced populations do attain the limiting fraction, since every mixed circle triple then has two equal sides.

## 6. Forcing exact containment

Take any sequence of extremizers. Use the circles and, in odd dimension, the line from §5. Call the points on this union the core. Each circle has $`b+o(n)`$ points, where $`b=n/p`$ in even dimension and $`b=\alpha n/p`$ in odd dimension. In odd dimension let $`m=(1-\alpha)n+o(n)`$ be the line population.

For a point $`z`$ outside the core we compare bad triples through $`z`$ with those through a replacement, using unordered pairs of other points. Pairs involving a further point outside the core contribute at most $`o(n^2)`$ to either count.

If $`z`$ has nonzero projection onto $`P_i`$, then all but $`O(n)`$ pairs from circle $`i`$ are bad with $`z`$. For apex $`z`$, fixing one circle point fixes a distance from $`z`$ with at most two realizations on the circle, since its projection is off center. For an apex on the circle, fixing the apex fixes the required distance to the other circle point, again with at most two realizations. In odd dimension a pair from the line is likewise bad with $`z`$ except for $`O(n)`$ pairs, since a sphere intersects a line at most twice.

### Even dimension

Suppose $`z\ne0`$. A replacement on any circle at an unused point has at most $`b^2/2+o(n^2)`$ bad triples, since mixed triples on the circles are good even with two radii. If $`z`$ has at least two nonzero plane projections, its old bad count is at least $`b^2-o(n^2)`$. Otherwise $`z`$ lies in one $`P_i`$, with norm different from that circle's radius. Fix a second circle $`j`$. For $`u`$ on circle $`i`$ and $`v`$ on circle $`j`$, the lengths $`\|z-v\|`$ and $`\|u-v\|`$ are different constants. For $`\|z-u\|`$ to equal either leaves at most four choices of $`u`$. Hence these mixed pairs alone give $`b^2-o(n^2)`$ bad triples. Both cases contradict extremality.

Only the origin can remain outside the circles. Dilate the circles separately about zero to equalize their radii. This preserves every within-circle count and keeps all mixed circle triples good. For triangles with the center and two points of one circle the only losses are antipodal pairs, also preserved. With the center and points on distinct circles the triangle is right and isosceles exactly for equal radii. Thus if the center occurs, the radii must already agree. This use of the common center has a precedent in Oppenheim's equal-volume example recorded by Erdős and Purdy, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3>.

If the center is absent, equalize the radii and move one of the circle points to the center. With the point in its old position, all but $`O(n)`$ pairs from the same circle were bad with it, by the sphere argument above. At the center at most $`n/2`$ pairs are bad. The improvement contradicts extremality, proving the even support assertion.

### Odd dimension

An outsider $`z`$ lies off the line, so has a nonzero projection on at least one plane. Move it to an unused point of a circle. The new bad count is at most $`(b^2+m^2)/2+o(n^2)`$, allowing pairs on that circle and pairs on the line. With one other circle point and one line point the only possible degeneracy uses the center and an antipodal pair, costing at most $`O(n)`$ triples.

If two plane projections are nonzero, the original bad count is at least $`b^2+m^2/2-o(n^2)`$. With just one nonzero projection, say onto $`P_i`$, consider in addition $`u`$ on circle $`i`$ and $`v`$ at height $`t`$ on the line. Write $`z_W`$ for the signed height of $`z`$. With common radius $`\rho`$,

```math
\|z-v\|=\|u-v\|\quad\Longleftrightarrow\quad
\|z\|^2-2tz_W=\rho^2.
```

This holds at most once in $`t`$, since an identity would put $`z`$ on circle $`i`$. At every other height at most four choices of $`u`$ give $`\|z-u\|`$ equal to either of the other lengths. These mixed pairs contribute at least $`bm-o(n^2)`$ bad triples in addition to $`(b^2+m^2)/2-o(n^2)`$ from the circle and line separately. In either case the improvement is at least a positive constant times $`n^2`$ for large $`n`$. Thus there are no outsiders.

## 7. The center correction

For a circular set $`X`$ of size $`c`$, write $`A(X)`$ for the number of antipodal pairs. When the center is included, the number of bad triples within the circle or using the center with two points of this circle is $`\binom c3-I(X)+A(X)`$. We prove, for $`c\ge8`$,

```math
\max_{|X|=c}\big(I(X)-A(X)\big)=T(c)-\mathbf 1_{c\equiv2\pmod6}. \tag{6}
```

Use the reflection notation of (2), <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/PROOF.md#4-triangles-on-a-circle>. For odd $`c`$ the regular polygon attains $`T(c)`$ without antipodes. For even $`c`$ with $`3\nmid c+1`$ delete one vertex from a regular $`(c+1)`$-gon. The remaining apices all have $`\delta_x=1`$ and $`h_x=0`$, and there are no equilateral triples. This gives $`T(c)`$ with no penalty.

Now $`c\equiv2\pmod6`$. Take a regular $`(c-1)`$-gon and add the antipode of one vertex. No equilateral triple occurs, since it would use two old vertices a third of a turn apart. At the ends of the new diameter reflection preserves the set. Each other old vertex reflects the old polygon onto itself but sends the added point to a missing antipode. Thus $`\sum\delta_x=c-2`$ and $`\sum h_x=2`$, giving $`I(X)=T(c)`$ and $`A(X)=1`$.

To do better requires $`I(X)=T(c)=c(c-2)/2`$ and no antipodes. As $`c`$ is even, (2) then requires $`\delta_x=1`$ at every apex and no equilateral triple. We show this is impossible. Put

```math
Y=\{2x:x\in X\}\subset\mathbb R/\mathbb Z,\qquad D=Y-Y.
```

Doubling is injective on $`X`$ by absence of antipodes. Translation by $`t\in D`$ is a composition of two of the reflections. The triangle inequality for half the size of the symmetric difference, invariant under bijections, gives $`|X\cap(X+t)|\ge c-2`$. Summing over $`D`$ counts at most $`c^2`$ ordered pairs. Thus

```math
c\le |D|\le \frac{c^2}{c-2}=c+2+\frac4{c-2},
\qquad |D|\le c+2\lt 3c/2.
```

In fact $`D`$ is a subgroup. For $`a,b\in Y`$, both $`Y-a`$ and $`Y-b`$ are subsets of $`D`$ of size $`c`$. Their overlap exceeds $`c/2`$. Translating back, $`|Y\cap(Y+t)|>c/2`$ for every $`t\in D`$. For $`t,u\in D`$ the two translates $`Y+t`$ and $`Y-u`$ therefore meet in $`Y`$, implying $`t+u\in D`$. The set contains zero and is closed under negation.

Let $`h=|D|`$, and let $`b_i`$ count the points of $`X`$ in each occupied coset. Summing the translation losses over $`D`$ gives

```math
\sum_i b_i(h-b_i)=ch-\sum_i b_i^2\le2h,
```

since two points differ by an element of $`D`$ exactly when in the same coset. If $`h`$ were even, $`D`$ would contain the half turn, so every $`b_i\le h/2`$ by absence of antipodes. This gives $`ch/2\le2h`$, impossible. The only odd possibility is $`h=c+1`$. If two or more cosets are occupied, $`\sum_i b_i^2\le(c-1)^2+1`$, since concentrating all but one point in one coset maximizes this sum among split partitions. Hence the left side is at least $`3c-2>2h`$. Thus $`X`$ is a regular $`(c+1)`$-gon missing one vertex. Since $`3\mid c+1`$ and $`c+1\ge9`$, deleting one vertex leaves an equilateral triple. This contradiction proves (6).

## 8. Counting all losses

In even dimension §6 forces the center, so $`s=n-1`$. Every triple on two or more circles, even with the center as third point, is good. By §7 the minimum number of bad triples for given large sizes is exactly $`\sum_i B_0(c_i)`$. The choices on different circles are independent.

In odd dimension normalize the radius to one. At least $`\sum_i B(c_i)`$ triples are lost within circles, and all $`\binom m3`$ triples on the line are lost. For each circle point the axial lemma gives at least $`\binom m2-J(m)`$ losses from pairs on the line. When $`m\ge4`$ one choice of nonzero heights attains the bound for every circle point, since the lengths depend only on the heights and common radius. Every triple with one such line point and two circle points is good, as is every mixed triple entirely on the circles. Choosing the circular sets by the circle lemma thus attains (4)'s loss for these sizes. Height zero would cost at least one additional pair per circle point by the axial lemma, so the center is absent in a large extremizer.

To justify minimizing over **all** nonnegative sizes, first treat the expressions as formal costs even at small arguments. Uniformly in the sizes, multiplying the costs by $`6/n^3`$ gives

```math
\sum_i(c_i/n)^3+O_d(1/n)
```

in even dimension. In odd dimension add $`(m/n)^3+3(s/n)(m/n)^2`$. At fixed $`a=s/n`$ the limiting circle sum has unique minimum $`a^3/p^2`$ at equal sizes by strict convexity. In even dimension $`a\to1`$. In odd dimension the remaining minimization is precisely that of $`g(a)`$ in §3. Rounding these optimal proportions to integers with the required sum gives comparison tuples. By the uniform error, every subsequential limit of normalized minimizing tuples must attain the continuous minimum. Hence every formal minimizing tuple has each required size linear in $`n`$ for large $`n`$. The same holds for actual extremizers by §§4–6. This proves (3) and (4).

## 9. A bounded integer search

For large $`n`$ it suffices to check the tuples satisfying

```math
\max_i c_i-\min_i c_i\le6,\qquad
\left|m-\frac n{2p^2+1}\right|\le6p+6
\quad\text{(second condition only in odd dimension)}.
```

Indeed, on each residue class modulo six,

```math
B(x)=x^3/6-x^2+q_x x,\qquad
q_x=
\begin{cases}
4/3 & x\text{ even},
\\ 5/6 & x\text{ odd and }3\nmid x,
\\ 3/2 & x\equiv3\pmod6.
\end{cases}
```

The correction from $`B`$ to $`B_0`$ is constant on that class. If $`x\ge y+7`$ are two circle sizes, changing them to $`x-6,y+6`$ decreases the sum of the cubic and quadratic terms by

```math
6(x-y-6)\left((x+y)/2-2\right).
```

This tends to infinity at a minimizing tuple by §8, while the change in linear terms is bounded. This proves the spread bound.

In odd dimension write $`D=2p^2+1`$, $`u_i=c_i-s/p`$ and $`\eta=\mathbf 1_{m\text{ odd}}`$. Hold $`u_i,q_{c_i},\eta`$ fixed in a polynomial extension of the cost with $`s=n-m`$. A step of $`6p`$ in $`m`$ changes each circle size by six in the opposite direction and preserves all residues at the endpoint. The terms outside the circle sum are

```math
m^3/6-m^2/2+m/3+s(m^2/2-2m+\eta/2).
```

Using $`\sum_i u_i=0`$, the derivative of the full cost with respect to $`m`$ is

```math
s\left(m-\frac{s}{2p^2}\right)+m+2s(1/p-1)
-\frac1{2p}\sum_i u_i^2-\frac1p\sum_i q_{c_i}+\frac13-\frac\eta2.
```

All terms after the first have total absolute value at most $`2n+21`$, since $`|u_i|\le6`$. If $`|m-n/D|>6p+6`$ at a minimizing tuple, take a step of length $`6p`$ toward $`n/D`$. By §8 the endpoint is feasible and $`s>n/2`$ throughout for large $`n`$. The first term equals $`sD(m-n/D)/(2p^2)`$, of constant sign and magnitude greater than $`3n`$ along the step. Hence the endpoint strictly lowers the cost, a contradiction.

The candidate list now has bounded size for fixed $`d`$. In even dimension increasing $`n`$ by $`6p`$ adds six to each circle size. In odd dimension increasing $`n`$ by $`6D`$ adds six to $`m`$ and $`12p`$ to each circle size. These translations preserve the bounds and residues and biject the full candidate lists for large $`n`$, since then the inverse shifts keep all sizes positive. Each candidate gives a polynomial along its progression. The ordering of a finite list of polynomials eventually stabilizes. Thus the answers are eventually quasipolynomial with periods dividing $`6p`$ and $`6(2p^2+1)`$, respectively.

## 10. If collinear midpoint triples count

Keep the convention of counting each unordered triple once but allow a collinear triple with two equal distances. Its middle point must be the midpoint. At most $`\binom n2`$ such triples are added, since each pair of endpoints determines one midpoint. Through any fixed point there are at most $`(n-1)/2`$ as midpoint and at most $`n-1`$ as endpoint. Thus the limiting fractions and concentration in §§1–5 are unchanged. Each comparison in §6 that moves a point has a margin of order $`n^2`$ and changes by only $`O(n)`$. Equalizing radii in even dimension still preserves within-circle counts, now makes every center triple good, and strictly improves center triples between unequal circles when the center is present. Hence the same containment conclusions hold, without any inference here about whether the line contains its origin in odd dimension.

In even dimension the center now costs nothing on antipodal pairs. Formula (3) holds with $`B`$ in place of $`B_0`$ by the circle lemma and the same limiting argument as §8.

In odd dimension (4) is strictly too small for large $`n`$. In the axial construction the first preimage added to the four-cycle and the old preimage of its target $`x`$ are $`x\pm\sqrt{x^2+1}`$. Together with $`x`$ they supply an extra counted triple on the line. All three remain present as the construction grows, and the optimal $`m`$ in (4) tends to infinity.

More precisely, for a fixed set $`A`$ of $`m`$ heights at radius one, let $`P(A)`$ count unordered nontrivial three-term arithmetic progressions in $`A`$, and $`J_A`$ count unordered pairs satisfying at least one of the opposite or predecessor conditions of the axial lemma. After optimizing the angular sets, the loss on this support is

```math
\sum_i B(c_i)+\binom m3-P(A)
+s\left(\binom m2-J_A\right).
```

All triples with one line point and two circle points now count, including the origin with antipodes. The remaining optimization over $`A`$ involves both pair relations and progressions. We do not evaluate this alternative odd-dimensional maximum.
