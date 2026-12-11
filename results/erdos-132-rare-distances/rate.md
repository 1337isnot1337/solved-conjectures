# A power lower bound for the number of rare distances in the plane

**Partial theorem, 11 December 2026.** Let $`P`$ consist of $`n`$ distinct points of the Euclidean plane. Write $`D(P)`$ for its set of positive distances. Let $`K`$ count the members of $`D(P)`$ occurring in at most $`n`$ unordered pairs. Then, for an absolute $`c>0`$ and all sufficiently large $`n`$,

```math
 K\ge c n^{1/32768}.
```

This gives a rate in [Erdős problem 132](https://www.erdosproblems.com/132). It leaves open the proposed nearly linear growth and the first question for every $`n\ge5`$.

The starting point is [Dwij Mehta's proof of divergence](https://github.com/dwijm12/erdos-132/blob/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean/README.md). Sections 1 and 2 give quantitative versions of tools from that proof. The new argument in Sections 3–6 estimates the 2-cores of many distance graphs **together**. It uses halfspaces in three dimensions to supply triples of reference points. The main difficulty is that the contacts at a vertex may have different radii. We distinguish radial motion from angular spread, retaining pairs of contacts at equal radii. This avoids the choice of a sparse band of convex layers. Section 7 finishes with Mehta's surplus argument. See also [sources and scope](rate-sources.md).

Throughout the proof, implicit constants are absolute. Suppose

```math
 J=\lfloor n^{1/16384}\rfloor,\qquad K\le\sqrt J ,
 \qquad \eta=1/16 .
```

The complementary case already gives the theorem. A distance with more than $`n`$ pairs will be called rich. Counting all pairs gives $`|D(P)|\le n/2+K`$. For $`t`$ distances there are at most $`2+2t^2`$ points, by fixing two of them and intersecting circles about those two. Thus there are at least $`J`$ distances for large $`n`$. Let $`\Lambda`$ consist of the $`J`$ largest, with minimum $`r`$ and maximum $`D`$.

## 1. Circles and separated points with a common incident length

### No circle has as many as $`n^{1-\eta}`$ points

Suppose a circle about $`o`$ does. In polar coordinates about $`o`$, call the points at a common positive radius a shell. For each shell of radius $`a`$ with angle set $`U\subset[0,2\pi)`$, we have $`|U-U|\ll n`$. Indeed a chord length determines its cosine and hence at most four real angle differences in this range.

Choose a pin at radius $`b>0`$ in $`P`$. The positive distances to that shell form a set of size at least $`(|U|-1)/2`$. For two such choices, with radii $`a,b`$ and $`a',b'`$ and shell angle sets $`U,V`$, the overlap of the two distance sets, when the **unordered pairs of radii differ**, is

```math
 \ll 1+n^{4/3}(|U||V|)^{-1/3}+n^2/(|U||V|).
 \tag{1}
```

Here and below the unordered pair retains repetitions. To see (1), apply the cosine rule to a common distance. The angles $`x,y\in[0,\pi]`$ at $`o`$ satisfy

```math
 \cos y=A+B\cos x,\qquad
 A=\frac{a'^2+b'^2-a^2-b^2}{2a'b'},\qquad B=\frac{ab}{a'b'}>0 .
```

We cannot have $`(A,B)=(0,1)`$, since the sum of the squares and the product determine the positive unordered pair. On the interior the second derivative of $`y`$ has the sign of

```math
 (1-A^2-B^2)\cos x-AB(1+\cos^2 x),
```

so we have a bounded number of strictly convex or strictly concave graph arcs and exceptional points. Split also according to the signs and shifts by multiples of $`2\pi`$ that turn each real difference with the pin angle into an angle in $`[0,\pi]`$. Each part is thus a graph of the same type on the original shell angle coordinates.

For detail, translate one such graph by all vectors in $`(-U)\times(-V)`$. Two distinct translates meet at most once, by strict monotonicity of the derivative. If the part has $`T`$ common distances, the translates give at least $`TL`$ incidences of $`L=|U||V|`$ curves with a grid of $`M=|U-U||V-V|\ll n^2`$ points. Joining consecutive grid points on each curve gives a simple graph with at least $`TL-L`$ edges and at most $`L^2`$ crossings. The crossing lemma gives $`TL\ll (ML)^{2/3}+M+L`$. One can obtain the lemma here by sampling vertices independently with probability $`4M/e`$ when the graph has $`e>4M`$ edges. Delete one edge per remaining crossing and use the planar bound of three times the vertex count. Crossing edges have four distinct ends because the curves meet at most once. This proves (1).

For two shells with sizes at least $`n^{1-3\eta}`$ the bound in (1) is $`O(n^{2/3+2\eta})`$. There are $`O(n^\eta)`$ nonempty shells in all. Otherwise take $`\lceil 4 n^\eta\rceil`$ pins at different positive radii, using the original large shell for every pin. Adding the sizes and subtracting the pairwise overlaps gives more than $`n`$ distances, since $`2/3+4\eta\lt1`$.

The shells of size below $`n^{1-3\eta}`$ therefore contain $`O(n^{1-2\eta})`$ points in total. Take the distances on each remaining shell from one of its own points. If there are at least two nonempty shells, take in addition the distances to the original large shell from a pin on a different shell. All the unordered radius pairs used are distinct. Thus

```math
 |D(P)|\ge n/2+n^{1-\eta}/2
             -O(n^{1-2\eta}+n^{2/3+4\eta})> n/2+K
```

for large $`n`$. If there is only one shell, each chord length occurs at most once per shell point on average over unordered pairs, since each point has at most two neighbors at that length. The possible center affects only one length. At least $`(n-2)/2-1`$ distances are then rare. Both cases contradict our assumptions.

### A quantitative version of the sparse anchor bound

A chain is a set in strictly convex position with an ordering in which all forward chords have directions in an interval of length $`\pi/3`$. Any set in strictly convex position can be covered by six chains. For a polygon, group vertices according to a chosen outward supporting normal, in six sectors of angle $`\pi/3`$. Within one sector, the two supporting lines at the ends of a chord bound its direction between the corresponding tangent directions, in boundary order. Sets of one or two points cause no problem.

Suppose a chain $`Q\subset P`$ has $`m`$ points separated by at least $`c_0 s`$ from one another, with $`s>0`$ and $`c_0>0`$ a fixed numerical constant. Suppose also that for every $`x\in Q`$ we can choose $`y_x\in P`$ with $`|x-y_x|=s`$. We claim

```math
 m\ll_{c_0} n^{1-\eta/21}= n^{1-1/336}.
 \tag{2}
```

On either side of $`x`$ in the ordering, the distance from $`x`$ grows by at least half the length of each successive step, by projection onto the preceding chord direction. Thus any interval of length $`s`$ contains the distances to $`O_{c_0}(1)`$ points of $`Q`$ from $`x`$.

Partition the nonnegative line into half-open intervals of length $`s`$. Keep ordered pairs $`(x,z)\in Q^2`$ for which the interval of $`|x-z|`$ and its two neighbors together contain at most $`C n/m`$ lengths of $`D(P)\cup\{0\}`$. At most $`3(n+1)m/(Cn)`$ intervals can fail this test. By the preceding bound, at least $`m^2/2`$ pairs remain for a sufficiently large fixed $`C`$. Give a pair the type

```math
 (|x-z|,\ |y_x-z|,\ \mathrm{sign}\det(y_x-x,z-x)).
```

There are $`O(n^2/m)`$ types by the triangle inequality. Cauchy–Schwarz gives $`\gg m^5/n^2`$ ordered pairs of pairs of the same type. Each determines a direct isometry carrying $`(x,y_x,z)`$ to $`(x',y_{x'},z')`$. There is a unique such map on the first two entries once $`x,x'`$ are given.

For a direct isometry $`g`$ put $`U_g=Q\cap g^{-1}Q`$. Write $`b=c_1(m/n)^2`$ with $`c_1>0`$ sufficiently small. The types just counted give a family of $`M\ge bm`$ distinct maps with $`|U_g|\ge bm`$. Indeed the pairs $`(x,x')`$ assigned to maps with smaller domains account for at most $`bm^3`$ matches, and any map accounts for at most $`m^2`$ matches.

We may suppose $`b^8m`$ exceeds a sufficiently large constant, since otherwise (2) follows at once. For maps in this family,

```math
 \sum_{h,g,g'} |gU_h\cap g'U_h\cap Q|\ge b^4 m M^3 .
```

In fact $`\sum_{h,g}|U_h\cap U_g|\ge b^2 m M^2`$ by Cauchy–Schwarz on $`Q`$. Square this sum and use Cauchy–Schwarz on the $`mM`$ choices of $`h`$ and an image point in $`Q`$. The terms with $`g=g'`$ cost at most $`mM^2`$. Thus there are distinct $`g,g'`$ for which, for $`\gg b^4 M`$ choices of $`h`$, the map $`k=g'^{-1}g`$ sends $`\gg b^4m`$ points of $`U_h`$ back into $`U_h`$.

No nonzero translation takes three points of $`Q`$ back into $`Q`$. Indeed three parallel segments with the same difference vector would force a non-extreme endpoint on the middle line parallel to that vector, by interpolating the two outer segments. If two lines coincide there are already three collinear points. Hence $`k`$ is a rotation about some $`w`$. Each conjugate $`hkh^{-1}`$ rotates about $`hw`$ by the same angle and takes $`\gg b^4m`$ points of $`Q`$ back into $`Q`$. Distinct conjugates have domains in $`Q`$ intersecting in at most two points, since their quotient is a nonzero translation. There are $`O(b^{-4})`$ distinct conjugates. Otherwise take a sufficiently large constant times $`b^{-4}`$ of their domains and use the sum of sizes minus pairwise intersections, recalling $`b^8m`$ is large.

For $`\gg b^8 M`$ maps $`h`$, the point $`hw`$ is therefore fixed. Each of these maps takes at least $`bm`$ points of $`Q`$ back into $`Q`$. Some point different from $`w`$ has $`\gg b^9 M`$ distinct images on one circle, by averaging and uniqueness of direct isometries on two points. The circle bound gives $`b^{10}m\ll n^{1-\eta}`$, proving (2).

## 2. The long edges

Let $`F`$ have vertex set $`P`$ with edges of lengths in $`\Lambda`$, equivalently of lengths at least $`r`$. We have $`r>D/2`$ for large $`n`$. Otherwise the two endpoints of a diameter see every point at distance at least $`D/2`$ from at least one endpoint, so $`2J`$ circles cover $`P`$, contrary to Section 1.

For each $`d\in\Lambda`$ repeatedly remove vertices of degree at most one from the graph of the single distance $`d`$. Its remaining graph is its 2-core. Let $`G`$ be the union of these cores, including the other points as isolated vertices. Each edge of $`G`$ has another edge of its own length at **each** endpoint.

The maximum degree of one core is at most $`8J`$. Indeed the neighbors of $`v`$ lie on a circle about $`v`$. Choose an open semicircle containing at least half of them and a median $`x`$ there in angular order. Take a second core neighbor $`y\ne v`$ of $`x`$. Every neighbor $`z`$ of $`v`$ on the opposite side of the line $`vx`$ from $`y`$ satisfies $`|z-y|>d`$. In coordinates with $`v=0`$ and $`x=(d,0)`$, the first coordinate of $`y`$ is positive since $`2x\cdot y=|y|^2`$, and $`(x-z)\cdot y>0`$. If $`y`$ is on the line, either open side works. There are at most $`2(J-1)`$ such points, by intersection with circles centered at $`y`$. This bounds the smaller side of the median and proves the degree bound. With at most $`n`$ edges removed for each length, we have

```math
 \max_v \deg_G(v)\le 8J^2,\qquad
 |E(F)|\le 5J^2n .
 \tag{3}
```

Call a point regular if its directions to all its neighbors in $`F`$ differ pairwise by angles of at most $`1/100`$ radian. There are

```math
 O(J n^{1-\eta})
 \tag{4}
```

irregular points. For each choose two neighbors violating the condition. Join it in an auxiliary graph to each other irregular point adjacent in $`F`$ to either chosen neighbor. The resulting graph admits an orientation of maximum outdegree at most $`2J n^{1-\eta}`$, by the circle bound. It therefore has an independent set of size at least its order divided by $`4J n^{1-\eta}+1`$, by successively taking vertices of at most the average degree. In an independent set each point is uniquely farthest from both its chosen neighbors among the points of the independent set. Both directions from the neighbors to that point are outward supporting normals to the convex hull there, by the strict inequality of distances. The exterior angles sum to $`2\pi`$, so such a set has bounded size. This proves (4).

## 3. Two geometric counting facts

### A linear collection of triples

There is a family $`\mathcal T`$ of $`O(n)`$ triples of distinct sites of $`P`$ with the following property. If $`q`$ has at least three neighbors in $`F`$ and $`p`$ is one of them, there is a triple containing $`p`$ in $`\mathcal T`$ all three of whose sites are neighbors of $`q`$.

Lift $`v=(x,y)`$ to $`(x,y,x^2+y^2)`$. The sites at distance at least $`r`$ from $`q`$ are cut out by a halfspace. The cut can be made strict since the set is finite. Every lifted point can also be isolated by a strict halfspace, using the tangent plane. Perturb the lifted sites into general position in three dimensions, preserving the finitely many strict cuts just specified.

Interpolate linearly between the affine function defining the neighbor set and one isolating $`p`$, both positive on $`p`$. Sites outside the neighbor set stay negative. Each neighbor other than $`p`$ leaves exactly once, at a different time by a generic choice of the isolating function. Thus a strict halfspace selects exactly three sites containing $`p`$ and contained in the neighbor set.

For completeness, only $`O(n)`$ different triples can be selected by strict halfspaces. Given one, take the closed cone of coefficients of affine functions nonnegative on the triple and nonpositive elsewhere. It has interior and contains no line, because the points affinely span space. On an extreme ray at least three independent constraints are tight, so the plane goes through three sites and has at most three sites strictly above. This elementary cone fact also follows by slicing with the sum of the signed evaluations equal to one, a compact polytope, and taking a vertex. Each oriented plane accounts for at most eight triples. Retain each site independently with probability $`1/2`$. With probability at least $`2^{-6}`$ the three sites on such a plane survive and none above it do. They then give a supporting triangle. The expected number of oriented supporting triangles is $`O(n)`$ by Euler's formula, counting either orientation for a sample of just three sites. This proves the bound. All uses below are back in the original plane.

### Distances determined by a few labels

We will need a set $`\mathcal L`$ of at most $`C J^{19}`$ positive numbers, depending only on $`\Lambda`$. Here are its two properties.

1. Suppose three distinct collinear contacts have distances in $`\Lambda`$ to two pins with different orthogonal projections onto the contact line. All distances between the contacts belong to $`\mathcal L`$.
2. Let $`p,a,b`$ be three distinct pins. Suppose a set $`Q`$ of at least 25 points consists of common neighbors in $`F`$ of these pins, and for each $`q\in Q`$ its **full** neighborhood in $`F`$ is not collinear. All distances between points of $`Q`$ belong to $`\mathcal L`$.

For property 1, use a coordinate $`t`$ along the line. The difference $`u`$ of the squared distances to the two pins is affine in $`t`$ with nonzero slope. The squared distance to the first pin is a quadratic in $`u`$ with leading coefficient the inverse square of that slope. Three distinct values determine that coefficient and hence all three separations. There are at most $`J^6`$ choices of labels.

For property 2 we first determine $`|p-a|`$ up to a bounded number of possibilities per choice of at most 15 labels. If five points of $`Q`$ are on a line, the middle one has a neighbor $`w`$ in $`F`$ whose projection onto that line differs from the projection of $`p`$. On at least one side along the line, the distance to $`w`$ is nondecreasing starting at the middle point. Thus three of the five have labels in $`\Lambda`$ to $`p,w,a`$. Property 1 places the three on the line up to isometry, and their distances to $`p,a`$ leave at most two positions for each pin.

Otherwise there are five points with no three collinear. Indeed a maximal subset with no three collinear, if of size at most four, would cover the remaining points by at most six lines each adding at most two points. Use the fifteen labels to those five points. We give a determinant argument for the needed rigidity, related to Mehta's lemma on three and five points.

First suppose the pins are collinear. Give them line coordinates $`0,A,B`$ starting at $`p`$. For a contact with projection $`t`$, the two differences of squared distances from the squared distance to $`p`$ are $`A^2-2At`$ and $`B^2-2Bt`$. Two distinct projections occur, so the data determine $`B/A`$ as the slope between these two coordinates, and then $`A^2`$ from the intercept $`A^2((B/A)^2-B/A)`$.

If the pins are noncollinear, put $`p=0`$ and let $`H`$ be the Gram matrix of $`a,b`$. For a contact $`q`$ the vector

```math
 z=(|q|^2-|q-a|^2,\ |q|^2-|q-b|^2)^t
```

is an invertible affine function of $`q`$. Put $`v=(|a|^2,|b|^2)^t`$. The five known values

```math
 |q|^2=\tfrac14(z+v)^t H^{-1}(z+v)
```

place the quadratic on an affine line in the six-dimensional space of polynomials of degree at most two. Indeed the five evaluations are independent, as a product of two line equations can vanish at any four of the points and miss the fifth. Write the quadratic as a symmetric matrix in homogeneous coordinates $`(z,1)`$. Its determinant is zero, since its translated form has rank two. The matrix in the direction of the affine line is nonsingular. A nonzero singular real conic has its real zeros contained in at most two lines, or a single point, and cannot contain our five points. Thus the determinant is a cubic with nonzero leading coefficient. Each of its at most three roots fixes the quadratic part and so fixes $`H`$.

Once $`|p-a|`$ is fixed, the two contacts whose distance we seek require only four additional labels to $`p,a`$. Each lies in an intersection of two circles about distinct centers. Taking all the possibilities in these arguments gives the claimed $`\mathcal L`$. Neither the third pin nor the extra pin in the collinear case has to be fixed in advance.

## 4. When two contacts are separated in the transverse direction

Call $`p`$ exceptional if there exist $`q,z,y`$ in $`P`$ such that $`pq,pz`$ are edges of $`G`$, $`s=|q-y|\in\mathcal L`$, and

```math
 |z-q|\ge s/100,\qquad
 |\det(q-p,z-q)|\ge |q-p|\,|z-q|/100 .
 \tag{5}
```

The witness $`y`$ may equal $`z`$. There are at most

```math
 O(J^{22} n^{1-1/672})
 \tag{6}
```

exceptional points.

Choose one witness for each point. Fix $`s`$, the length $`d=|p-q|`$, the sign in (5), and a direction interval of width $`10^{-5}`$ for $`q-p`$. Suppose there are $`m`$ points in this class. On these points join $`p`$ to $`p'`$ if $`p'`$ is an $`F`$-neighbor of $`q`$ or $`z`$, or conversely with primes interchanged. There are $`O(J^4 n)`$ conflicts. A given site is chosen as $`q`$ or $`z`$ by at most $`8J^2`$ points since they are core edges, and the sum of the degrees in $`F`$ is $`O(J^2 n)`$ by (3). Take an independent subset of size $`\gg m^2/(J^4n)`$ by the elementary independent-set bound $`m^2/(2e+m)`$ for $`e`$ edges. For example take the vertices preceding every neighbor in a random order and use Cauchy–Schwarz.

For these points the chosen contacts $`q`$ are distinct and in strictly convex position. Each $`p`$ has its own $`q`$ uniquely farthest among the selected contacts. We claim that two contacts $`q,q'`$ are separated by at least $`10^{-6}s`$. If not, write $`u=(p'-p)/|p'-p|`$ and $`v=(p+p')/2`$. The inequality $`|p'-q|\lt r\le |p-q|`$ and the corresponding three inequalities imply

```math
 (q-v)\cdot u,\ (z-v)\cdot u>0,\qquad
 (q'-v)\cdot u,\ (z'-v)\cdot u\lt0 .
```

In particular the two signed projections of $`q-v,q'-v`$ have magnitude below $`10^{-6}s`$. The common direction interval and length $`d`$ give $`|p-p'|\le 10^{-5}d+10^{-6}s`$. Since $`s\le D\le 2d`$, the dot products of $`u`$ with the unit directions of $`q-p`$ and $`q'-p'`$ have magnitude below $`10^{-4}`$.

Thus $`u`$ is nearly perpendicular to both directions, on the same side of each. By (5) and the fixed determinant sign the projections of $`z-q`$ and $`z'-q'`$ onto $`u`$ have the same sign and magnitudes at least $`s/20000`$. Indeed in each orthonormal frame along the radial direction and its positive perpendicular, the radial component of the unit vector $`u`$ is below $`10^{-4}`$ in absolute value and the transverse component has magnitude above $`0.99`$. Either sign contradicts the displayed strict inequalities. This proves the separation claim.

One of six chains contains at least a sixth of the selected contacts. Apply (2) to that chain with the chosen $`y`$ as witness. It follows that $`m^2/(J^4n)\ll n^{1-1/336}`$, giving $`m\ll J^2 n^{1-1/672}`$. There are $`O(J^{19}J)`$ classes including the bounded number of signs and intervals, which proves (6).

## 5. Collinear neighborhoods

Some sites can have all their $`F`$-neighbors on a line. We will discard edges incident with them, at the cost of $`O(n)`$ edges of $`G`$.

By (3), (4) and (6), all $`G`$-edges incident with irregular or exceptional points together number

```math
 O(J^3 n^{1-\eta}+J^{24} n^{1-1/672})=o(n)
 \tag{7}
```

since $`24/16384\lt 1/672`$. In fact we can also discard all edges at sites $`p`$ with at least one irregular core neighbor. There are $`O(J^3 n^{1-\eta})`$ such sites, so this adds at most $`O(J^5 n^{1-\eta})=o(n)`$ edges.

Suppose $`p`$ is regular and not exceptional, all its $`G`$-neighbors are regular, its $`F`$-neighbors are collinear on $`L`$, and it has at least five $`G`$-neighbors. Choose a median $`q`$ of its $`G`$-neighbors along $`L`$. There is another neighbor at the same distance from $`p`$ as $`q`$. Since the two equal-radius neighbors cannot lie on opposite rays from a regular point, the center is off the line. The perpendicular from $`p`$ to $`L`$ bisects that chord, and the direction from $`p`$ to $`q`$ is within $`1/200`$ radian of this perpendicular, by regularity.

At $`q`$ there is a second neighbor $`w\ne p`$ in the same core. Its projection on $`L`$ differs from that of $`p`$. Otherwise $`w`$ would be the reflection of $`p`$ in $`L`$, giving an angle of at least $`\pi-1/100`$ at $`q`$, contrary to regularity. The distance to $`w`$ is nondecreasing on one side of $`q`$ along $`L`$. Thus $`q`$ and two more core neighbors of $`p`$ on that side have labels in $`\Lambda`$ to $`p,w`$. By property 1 in Section 3, $`|q-z|\in\mathcal L`$ for one such other neighbor $`z`$. As $`z-q`$ lies along $`L`$, (5) holds with $`y=z`$. This contradiction proves the claimed discard bound.

## 6. Counting all the cores together

We prove

```math
 |E(G)|\ll n .
 \tag{8}
```

Use ordered incidences $`(p,q)`$ of edges of $`G`$. At each $`p`$ and for each length, pair up the neighbors of that length arbitrarily, leaving at most one unused. There are at least two such neighbors whenever there is one, so this retains at least two thirds of the incidences. Remove entire pairs if the center is irregular or exceptional, or if either contact is irregular or has collinear $`F`$-neighborhood. By (7) and Section 5 we lose $`O(n)`$ incidences. We use the original graphs for all tests. In particular every contact that remains has at least three neighbors in $`F`$.

Fix a center $`p`$ having remaining pairs. Put $`d_q=|q-p|`$ and $`u_q=(q-p)/d_q`$ for its contacts. Choose a shortest contact $`q_0`$ and abbreviate $`d_0=d_{q_0},u_0=u_{q_0}`$. Call a pair radial if **both** its members $`q`$ satisfy

```math
 d_q-d_0\ \ge\ 2D|u_q-u_0|.
 \tag{9}
```

Every radial contact is adjacent in $`F`$ to every neighbor $`w`$ of $`q_0`$ in $`F`$. Indeed the direction $`q_0-w`$ makes angle at most $`1/100`$ with $`u_0`$, since $`q_0`$ is regular and $`p`$ is one of its neighbors. Write

```math
 q-w=(q_0-w)+(d_q-d_0)u_0+d_q(u_q-u_0).
```

Projection onto the direction $`q_0-w`$ gives $`|q-w|\ge |q_0-w|`$ by (9). If there were at least 25 radial contacts, they would therefore be common neighbors of $`p`$ and two other fixed neighbors of $`q_0`$. Property 2 in Section 3 puts the separation of any radial pair in $`\mathcal L`$. That pair has equal radii about $`p`$ and angular width at most $`1/100`$, so its chord is nearly perpendicular to the first radius. It satisfies (5), a contradiction. Discard the fewer than 25 radial contacts per center.

Consider the set $`Q`$ of remaining contacts at $`p`$, if nonempty. Put $`W=\max_{q\in Q}|u_q-u_0|`$. We have $`W>0`$ and $`W\le 1/100`$. Each pair has at least one contact failing (9), so **both** members have $`d_q-d_0\lt 2DW`$. In particular the diameter of $`Q`$ is at most $`4DW`$.

No two points of $`Q`$ have distance in $`\mathcal L`$. To prove this, suppose $`q,y\in Q`$ have such a distance $`s`$. Pick $`z`$ from $`Q\cup\{q_0\}`$ with $`|u_q-u_z|\ge W/2`$, using the two directions at separation $`W`$. We have $`|z-q|\le 4DW`$, and the component of $`z-q`$ perpendicular to $`u_q`$ has magnitude

```math
 d_z |\det(u_q,u_z)|\ge (D/2)\,(0.99 W/2)>DW/5 .
```

Since $`s\le 4DW`$, this gives (5) and the desired contradiction. The contact $`q_0`$ is available as a witness even if its pair was discarded.

Finally assign each remaining incidence $`(p,q)`$ a triple in $`\mathcal T`$ containing $`p`$ and lying in the $`F`$-neighborhood of $`q`$. For a fixed triple and fixed choice of $`p`$ in it, there can be at most 24 assigned contacts, by property 2 in Section 3 and the preceding paragraph. Thus there are at most $`72|\mathcal T|=O(n)`$ incidences left. This proves (8).

## 7. Surplus from the smallest rich distance

Write $`B_J`$ for the first $`J`$ convex layers of $`P`$, successively removing the vertices of the current convex hull. Every $`F`$-edge lies inside $`B_J`$. For a point that survives $`J`$ removals and a fixed other point, one can find $`J`$ successively larger distances to that other point, by going up the layers. Indeed each nonvertex is a convex combination of the current vertices and the squared distance to a fixed point is strictly convex.

There is a smallest rich distance $`\delta`$, since $`K\lt J`$. A square of diameter at most $`\delta`$ contains at most $`2+2(K+1)^2`$ points, since at most $`K+1`$ lengths occur there. A disk of radius $`\delta`$ can be covered by a bounded number of these squares. In particular each point has $`O((K+1)^2)`$ neighbors at distance $`\delta`$.

On each of the at most $`6J`$ chains covering $`B_J`$, take those points incident with a $`\delta`$-edge. Greedily select a subset at pairwise distance greater than $`\delta`$, losing a factor of at most $`O((K+1)^2)`$ by the disk bound. Each selected point has a witness at distance $`\delta`$, so (2) shows there were at most $`O((K+1)^2 n^{1-1/336})`$ incident points per chain. Thus the total number of $`\delta`$-edges meeting $`B_J`$ is

```math
 O(J(K+1)^4 n^{1-1/336})=o(n).
```

It follows that $`P\setminus B_J`$ contains $`\gg n/(K+1)^2`$ points, since it supports at least $`n/2`$ edges at distance $`\delta`$.

For every rich $`d\in\Lambda`$ the distance graph on $`B_J`$ has more than $`n`$ edges. Removing a vertex of degree at most one cannot decrease edges minus vertices. Its core therefore has at least $`n-|B_J|\gg n/(K+1)^2`$ edges. The sum over at least $`J-K`$ such distances, compared with (8), gives

```math
 (J-K)\frac{n}{(K+1)^2}\ll n .
```

Consequently $`K\gg\sqrt J\gg n^{1/32768}`$, as claimed.
