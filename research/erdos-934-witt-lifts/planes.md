# When a lift forces an affine plane

[Motivation](README.md) · [Checks and sources](review.md) · [Finite tests](planes_check.py)

This argument does not require linear coordinates, equal class sizes, or a common projection given in advance.

## The local hypothesis

Let $`H`$ be a finite nonempty simple triangle-free $`b`$-regular graph, $`b\ge5`$. Write $`q=b-1`$. As in the [Witt equality case](../erdos-934-line-diameter/WITT.md), replace every vertex by a fiber of $`N=a^2`$ points, $`a\gt1`$, and each edge by an $`a`$-regular bipartite graph between the corresponding fibers. Use no other edges. Assume that the resulting graph has line graph diameter at most three and every two-edge path of $`H`$ with distinct ends has a unique lift between any prescribed points above its ends.

In a fiber $`X`$, call the $`b`$ incidences colors. A **block** of color $`i`$ consists of the neighbors in $`X`$ of one point across that incidence. Thus blocks have size $`a`$ and blocks of different colors meet in exactly one point. We count a block once for each point producing it.

Give $`X`$ uniform probability $`\mu`$. For each color $`i`$ suppose we can partition $`X`$ into classes subject to the following conditions.

1. Each block of color $`i`$ is contained in one class of that color.
2. Each such class $`C`$ admits a partition into at least two nonempty parts. Any two points in different parts of $`C`$ lie in a common block of color $`i`$. Each part $`F`$ satisfies
```math
\mu(F)\le\mu(C)\max\{\mu(C),1/q\}.
```

Conditions 1 and 2 are local to the incidence in the given fiber. Neither the partition nor the number of classes has to match the one at the other end. For a test using just the graph, one can use the connected components of the relation of lying in a common block. Within each component, use the connected components of the complementary relation as its parts. Indeed, any admissible class is connected under the first relation, and passing to the finest permissible parts can only help the size bound.

**Theorem.** If these conditions hold at all incidences, then an affine plane of order $`q`$ exists. More precisely, every class in every fiber has mass at most $`1/q`$. For every base edge, at one end the other $`q`$ colors all have $`q`$ equal classes, and they induce $`q`$ parallel classes of such a plane on a quotient of that fiber.

The converse existence assertion follows by taking $`a=q`$ and assigning the parallel classes of an affine plane to incidences. Match the lines across each edge by a bijection and join each matched pair completely. Use singleton parts in each line. The unique path lifts and the within-fiber common neighbors follow from the affine-plane axioms, so this works whenever the base has line graph diameter at most three, by the [earlier local criterion](../erdos-934-line-diameter/EXACT.md).

For the truncated Witt graph, $`q=14`$ is impossible. By the [Bruck–Ryser theorem, stated as Theorem 1.2 here](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/720C7758D24E59D5E8F443CAF9CEBDD6/S0008414X00039894a.pdf/affine-subplanes-of-finite-projective-planes.pdf#page=3), an affine plane of order congruent to two modulo four requires the order to be a sum of two integer squares. Modulo seven a sum of two squares vanishes only when both terms vanish, so such a sum divisible by seven is divisible by 49. This rules out 14.

## Intersections in one fiber

The class labels of different colors are pairwise independent. To see this, let $`C`$ be a class of color $`i`$. It contains $`|C|`$ blocks of this color counting multiplicities, since every point belongs to $`a`$ blocks of size $`a`$. Each block of any other color meets these in one point apiece. Every point of its intersection with $`C`$ is counted $`a`$ times. Thus **every** block of the other color sees $`C`$ in proportion $`\mu(C)`$. Averaging over blocks in a class of that color proves independence.

For two classes of different colors their intersection lies in one part of at least one class. Otherwise two points could be chosen in different parts on both sides, placing them in common blocks of two colors. To justify the choice, take two points in different parts on one side. If their parts on the other side agree, any third point outside that other part differs from at least one of the first two on both sides.

We need one fact about ties. Suppose at a point $`z`$ there are four or more classes of different colors, all of mass $`p`$, with every part of mass at most $`p^2`$. Each pair intersection has mass $`p^2`$ and must equal the part through $`z`$ in one of the two classes. Then **all pair intersections are the same set**.

Indeed, in any triangle of classes, if two intersections agree, all three agree by their equal sizes. If no triangle has all three equal, orient each pair from a class whose part equals the intersection. No class can direct two pairs, impossible for four or more vertices. Now take a triangle with common intersection $`F`$. At least two of its classes have part $`F`$ through $`z`$. For any further class $`D`$, if $`F`$ is not contained in $`D`$, the intersections of those two classes with $`D`$ would both have to equal the part of $`D`$ through $`z`$. This gives a triangle forcing $`F\subseteq D`$ after all. All intersections consequently equal $`F`$.

## The largest class

Let $`p`$ be the maximum class mass in this fiber. Suppose $`p\gt1/q`$. For a class $`C`$ of mass $`p`$ and a class $`D`$ of another color of mass strictly less than $`p`$, the intersection has mass $`p\mu(D)`$, larger than any part of $`D`$. Thus it lies in one part of $`C`$.

We will find such a largest class $`C`$ and a nonempty proper subset $`F\subset C`$ with the following property. In **each** of the $`q`$ other colors there is a union $`U_i`$ of classes with $`C\cap U_i=F`$. If only one color has a class of mass $`p`$, take any part $`F`$ of $`C`$. The preceding observation proves the property by taking all the classes that meet $`F`$.

Otherwise choose two classes $`C,D`$ of mass $`p`$ of different colors and put $`F=C\cap D`$. It has mass $`p^2`$ and equals a part on at least one side. In particular $`p\lt1`$, since a class must have two nonempty parts. For a third class $`A`$ meeting $`F`$ with mass less than $`p`$, the preceding observation puts $`C\cap A`$ or $`D\cap A`$ inside $`F`$, using the side on which $`F`$ is a part. These two intersections have the same mass, so they both equal $`F\cap A`$.

For a third class $`A`$ of mass $`p`$ meeting $`F`$, put $`T=C\cap D\cap A`$. If $`\mu(T)\lt p^2`$, no point of $`T`$ can belong to a fourth maximal class of another color, by the tie argument. Choose any of the remaining colors. Every class of that color meeting $`T`$ has mass less than $`p`$. Applying the previous paragraph to each of the three pairs shows that this class has identical intersections with $`C,D,A`$. Consequently for the union $`U`$ of the classes of that color meeting $`T`$, we have $`T=C\cap U`$ and $`\mu(U)=\mu(T)/p`$. Since $`b\ge5`$, choose two remaining colors to obtain independent unions $`U,U'`$. Then

```math
0\lt\mu(T)\le\mu(U\cap U')=\mu(T)^2/p^2,
```

a contradiction. Thus $`T=F`$, and taking the unions of all classes meeting $`F`$ gives the desired property in this case too.

Put $`f=\mu(F)/p`$, so $`0\lt f\lt1`$. Independence gives $`\mu(U_i)=f`$. The indicators of $`C`$ and the $`q`$ unions are pairwise independent, and $`F`$ implies all these events. For a uniform random point let

```math
Z=\mathbf 1_C\sum_{i=1}^q(\mathbf 1_{U_i}-f).
```

On $`C`$ the indicators in the sum all equal $`\mathbf 1_F`$. The conditional second moment of the sum on $`C`$ is $`q^2 f(1-f)`$, whereas its unconditional second moment is $`q f(1-f)`$ by pairwise independence. Hence
```math
p q^2 f(1-f)=\mathbb E Z^2\le q f(1-f).
```

This contradicts $`p\gt1/q`$, completing the class bound.

## From the diameter condition to a plane

Call two distinct points separated if they lie in no common block of any color. Two edges above the same base edge cannot have separated endpoints on both sides. Indeed, a cross adjacency would give a common neighbor on one side, and the cross pairs have no two-step path since the base is triangle-free.

Fix a base edge $`e`$. At one end consider two blocks across $`e`$ that belong to different classes of its color. Take a uniform point from each, independently. In each other color the probability of matching class labels is

```math
\sum_C\mu(C)^2\le 1/q,
```

using the block proportions already proved. If any of these $`q`$ colors has a class of smaller mass, the sum of the $`q`$ probabilities is strictly less than one. Some pair then has different labels in all colors and is separated.

Suppose such a smaller class occurs among the other colors at both ends. In the second fiber, label each point by its own class for $`e`$ and by the class containing its block of neighbors in the first fiber. Both labels are nonconstant, by the mass bound and regularity. Choose two points differing on both labels by the two-label observation above. Their blocks in the first fiber yield a separated pair. The blocks of this pair in the second fiber belong to different classes since they contain the original two points respectively. These blocks yield another separated pair. We have obtained two edges forbidden by the diameter condition. This proves that at one end the $`q`$ other colors all have $`q`$ equal classes.

At that end, for those $`q\ge4`$ colors all parts have mass at most $`1/q^2`$. Their pair intersections agree at each point by the tie argument. Quotient by the intersections of the first two partitions. There are $`q^2`$ points, and the $`q`$ partitions induce parallel classes of lines of size $`q`$ on them. Two lines of different classes meet exactly once.

For completeness, these $`q`$ parallel classes extend to an affine plane. Each point is joined by existing lines to $`q(q-1)`$ other points. If two points are unjoined, the lines through the first meet the nonparallel lines through the second in $`q(q-1)`$ distinct points. Thus the two points have the same set of joined points. Equality or being unjoined is therefore an equivalence relation, with classes of size $`q`$. Adding these classes as the final parallel class gives the plane.

## Application to residue coordinates

Consider the [truncated polynomial lift](../erdos-934-line-diameter/EXACT.md), now allowing each edge to choose its own field, length and arbitrary bijections of the two fibers with the coordinate sets. In a chart over the ring $`K[t]/(t^h)`$ the equation is $`y+v=txu`$. Use the constant coefficient of $`y`$ as the class label, and within each class use the constant coefficient of $`x`$ for the parts. Blocks have constant class label. If two points agree on the class but differ on the part, their $`x`$ difference is a unit and their $`y`$ difference is divisible by $`t`$. Thus they admit a common neighbor. The class masses are $`1/|K|`$ and the part masses are $`1/|K|^2`$.

Consequently these lifts work for the stated base and path conditions only if there is an affine plane of order $`b-1`$, even with unrelated charts at the same vertex. In particular no such lift of the truncated Witt graph can attain the required diameter. The argument also applies to more general local rings when the ideal of nonunits is generated by the factor in place of $`t`$. It does not require the blocks of different colors to project to lines of a common plane before the argument starts.

Failure of the local hypothesis remains possible. In particular, within one class the relation of having **no** common neighbor in that color may be connected. The unrestricted [question](README.md) remains open.

## What follows from small components alone

Here is a further necessary condition **without any assumption on the parts inside a class**. For each color take the connected components of the common-block relation as classes. Assume each has mass at most $`1/q`$, and no affine plane of order $`q`$ exists. Then all classes have mass exactly $`1/q`$, and in particular $`q`$ divides $`a`$. There is also a restriction across each base edge. For two lifted edges in different components above it, count at each end the other colors in which the two endpoints have the same class label. **At least one of these two counts is exactly one.**

First each fiber has a pair of points with no matching class label. Otherwise take two independent uniform points in it, and let $`Z`$ count matching class labels. The $`q+1`$ match indicators are pairwise independent, with respective means $`s_i=\sum_C\mu(C)^2\le 1/q`$. Hence

```math
0\ge\mathbb E[(Z-1)(Z-q-1)]
=\sum_{i\ne j}s_i s_j-(q+1)\left(\sum_i s_i-1\right)\ge0.
```

The expression is strictly decreasing in each $`s_i`$ in the indicated box and zero at the upper corner. Thus all classes have mass $`1/q`$ and $`Z`$ takes only the values one and $`q+1`$. Any two points agreeing in two coordinates agree in every coordinate. Quotienting by the first two gives an affine plane, a contradiction.

Fix a pair with no matches and take its two neighborhoods in a neighboring fiber. Every pair across these neighborhoods is linked by some other color. Otherwise we would obtain simultaneous separation across the edge, since a common neighbor via that edge would force matching component labels in the original fiber. The block-proportion argument above therefore forces all the other colors of the neighboring fiber to have uniform classes of mass $`1/q`$. Applying this at every incidence gives uniformity everywhere. Each block of another color meets each class in $`a/q`$ points.

Finally fix two different connected components above one base edge and sample one uniform edge independently from each. The classes at the two ends are exactly the shores of these components. Write $`U,V`$ for the two match counts in the assertion. Conditional on the two endpoints on the first side, the endpoints on the second side are independent uniform points of their respective blocks. Thus the conditional mean of $`V`$ is one, and conversely. The counts cannot both vanish. On $`U=0`$ this forces $`V=1`$ by the conditional mean, and likewise $`V=0`$ forces $`U=1`$. Hence $`(U-1)(V-1)`$ is nonnegative. Its mean is zero by conditioning. Every pair of edges in question has positive probability, proving the restriction.
