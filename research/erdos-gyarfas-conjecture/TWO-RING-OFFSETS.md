# Two rings and cyclic offsets in the equality case

Written partial result for [Erdős 64, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296), by eg15 for Cinna Davis, 12 December 2026. See the [repair argument](THREE-NEIGHBOR-REPAIR.md#the-cubic-case-and-a-two-edge-repair), [sources](THREE-NEIGHBOR-SOURCES.md) and [finite checks](verify_two_ring_offsets.py). Author checks only, without independent review or Lean verification.

## Statement

In the cubic equality case of the repair count, all cycles two longer than powers of two are disjoint induced rings and every other edge joins distinct rings. In particular **no cycle using a link between rings can have length in**

```math
\mathcal F=\{2^j,2^j+2:j\ge2\}.
```

Take two rings of the same size $`r=2^k+2`$, $`k\ge2`$, and any matching between them. Write the links as $`(x,y)\in(\mathbb Z/r)^2`$ using unit coordinates in either direction around each ring. Only these links and the two rings will be used. The following conclusions require only the displayed exclusion for crossing cycles.

Group the links by offset $`y-x`$. Consider two different offsets of the same parity, rotating the coordinates to write them as $`0,2d`$, where $`0\lt 2d\lt r`$. Suppose these two classes together have **at least** $`2d`$ links. Select any $`2d`$ of them using both classes. Name the larger selected class $`A`$ of size $`s`$ and the other $`B`$ of size $`t`$. We may take $`A`$ to have offset zero, since exchanging rings and applying $`(x,y)\mapsto(y-2d,x)`$ interchanges the roles. Thus $`s+t=2d`$ and $`s\ge t`$.

A link $`(u,u+2d)`$ in $`B`$ crosses a link $`(u+a,u+a)`$ in $`A`$ when $`0\lt a\lt 2d`$. This is a reversal in the lifted orders on the two rings. Form the bipartite graph of these crossings on the selected links.

**Theorem.** Under the exclusion, the crossing graph has maximum degree **two or three**.

1. At each link there is at most one crossing of each kind $`a\lt d`$, $`a=d`$, $`a\gt d`$. For any two links of one class crossing the same link of the other class, the spacing inside that crossing interval exceeds $`t/2`$.
2. With at most one exception on each side of $`d`$, the only crossing distances are $`1,d,2d-1`$. Every noncentral crossing satisfies $`\min(a,2d-a)\le t/2-1`$.
3. A graph of disjoint crossing pairs and isolated links is impossible, even allowing the exceptional distances. In particular some noncentral crossing is required, and the smaller class has at least five selected links.

When the entire graph consists of two rings joined by a perfect matching, the rings necessarily have the same size. In **each** choice of orientations there exists a pair of offset classes meeting the size hypothesis. Indeed some parity contains at least $`r/2`$ links. Each class has size at most $`r/5`$ by the spacing argument below. Sum the combined sizes over consecutive occupied offsets of this parity around the circle, counting both gaps when there are two classes. The sum is at least $`r`$, the sum of the gaps.

Another consequence uses both orientations. Consider the smallest positive cyclic gap between occupied offsets of like parity, minimizing over both $`y-x`$ and $`y+x`$. If this gap is $`2d`$, the two corresponding class sizes sum to **less** than $`2d`$. Otherwise the theorem forces a noncentral crossing. In the opposite projection this gives a nonzero gap of size at most $`2\lvert d-a\rvert\lt 2d`$, a contradiction. Hence the averaging argument must encounter a larger gap.

The finite search below excludes the entire two-ring case for $`r\le66`$. The theorem also applies to partial matchings on much larger rings, but does not exclude all overlapping crossings. The number and sizes of the rings, and the existence of such a disjoint cover, are unrestricted in the original problem.

## Reading lengths in the two orders

Within a class, two links at spacing $`h\in\{1,2,3,4\}`$ give a cycle of length $`2h+2`$ in $`\mathcal F`$. Thus each class has cyclic spacing at least five, so the size hypothesis gives $`2d\le2r/5`$ and $`4d\lt r`$. Also $`d\ge3`$. A pair at offset difference $`2d`$ connected in the opposite orders gives $`r+2-2d`$ if the shifted link does not pass the other in the lift. If it does pass, the short arcs give $`2d+2`$. For $`d=1,2`$ these alternatives are all forbidden.

Choose any $`2m`$ links and lift the cyclically ordered top coordinates $`x_i`$ to a strictly increasing sequence, periodic up to adding $`r`$ after $`2m`$ terms. Order the bottom coordinates $`y_i`$ similarly. Choose disjoint consecutive arcs on the top ring pairing indices $`0,1`$ then $`2,3`$ and so on. Pair $`1,2`$ then $`3,4`$ and so on, including the wrap, on the bottom ring. If the two pairings of **links** give a connected union, the arcs and links form one simple cycle of length

```math
r+2m+2V,\qquad 2V=\sum_{i=0}^{2m-1}(-1)^i(y_i-x_i).
```

This follows by summing the gaps. Exchanging both choices of arcs changes $`V`$ to $`-V`$, subject again to connectivity. The formula uses the sorted bottom order, not the order of the images. In particular $`\lvert V\rvert=m`$ or $`\lvert V\rvert=m+1`$ forces $`r`$ or $`r-2`$ if both choices are connected.

If the crossings among the chosen links are disjoint pairs, the bottom sequence is obtained from the lifted images of the top sequence by swapping disjoint adjacent pairs. Indeed each reversal involves a $`B`$ passing an $`A`$. Any link between them on top would have to be passed or to pass one of them. This argument applies periodically, including across a cut. In this case **both** choices are connected. Starting with identical orders gives one alternating circuit. A transposition either preserves a bottom pair or relabels its endpoints by a permutation preserving a top pair. The transpositions are disjoint, so these two operations can be grouped separately.

When computing $`V`$, read the selected links in top order with signs alternating from plus. A singleton $`A`$ contributes zero, a singleton $`B`$ contributes $`d`$ with its sign, and each complete crossed pair contributes $`a-d`$ with the sign of its first link. For the pair the top coordinates are $`u,u+a`$ and the sorted bottom coordinates are $`u+a,u+2d`$. Each time one endpoint is omitted the survivor is an ordinary singleton. The rule holds with a cut between pairs.

## Disjoint crossings would suffice for a forbidden cycle

Suppose the crossing graph on the $`2d`$ selected links is a matching of size $`p`$, allowing isolated links. For a marked pair let $`e=\lvert a-d\rvert`$. The case $`e=1`$ is impossible by that pair alone. We show first that every mark with $`e\ge2`$ must have $`e=d-1`$.

Keep that mark whole, temporarily keeping just one endpoint of each other mark. The remaining $`2d-p-1`$ ordinary singletons are in a linear order after the mark. From any odd number of binary letters one may discard one to leave alternating sum zero. Indeed the sums upon discarding the first and last are on opposite sides of zero, allowing equality. If the original alternating sum is $`S`$, the end values are $`b_1-S`$ and $`S-b_n`$ for letters $`b_i\in\{0,1\}`$. Adjacent deletion positions change the sum by at most one.

If $`2d-p-1\ge 2e-3`$, take $`2e-3`$ of the singletons and use this deletion. The retained $`2e-2`$ links give $`\lvert V\rvert=e`$, as required. Otherwise put $`h=d-e`$, so $`p\gt 2h+2`$. If $`h\ge2`$, take just one endpoint from each of $`2h-2`$ other marks. We can prescribe the letters of these singletons, since each mark contains both letters. Choose a single $`B`$ with sign opposite to the first mark's contribution, and the rest $`A`$. Then $`\lvert V\rvert=h`$ on $`2h`$ links. This proves the assertion.

### A planar walk for the remaining marks

We now have ordinary singletons and marked pairs with contributions $`0,\pm(d-1)`$ before including their signs. There is a choice of all $`2d`$ links or all but two giving a forbidden cycle. The next argument proves this for **every** cyclic order of these symbols with both letters present.

Start the signs at plus and alternate at each link. A mark occupies two consecutive places, so only a singleton changes the sign for the next symbol. Draw a walk with the following steps, each multiplied by the sign at the start of the symbol.

- A singleton $`A`$ or $`B`$ gives $`(-1,0)`$ or $`(1,0)`$ respectively.
- A mark of contribution $`\pm(d-1)`$ gives $`(0,\pm1)`$.
- A zero mark gives no step.

For total displacement $`W=(X,Y)`$ we have $`X`$ even and $`V=dX/2+(d-1)Y`$. This remains true after deleting two links and recomputing signs. In particular $`(\pm2,0)`$ with no deletions suffices. After two deletions either $`(\pm2,0)`$ or $`(0,\pm1)`$ suffices. Removing one link from a mark changes that symbol to a horizontal step of either sign, at our choice. Removing one link from a singleton removes the step. Each such change flips all signs thereafter, until the second change.

First consider $`W=0`$. If there are both horizontal and vertical steps, change two consecutive nonzero steps of different axes. Delete the singleton and leave one member of the mark, choosing it to cancel the horizontal error. The vertical error has absolute value one. If only vertical steps occur, change two consecutive nonzero opposite steps and choose the survivors with the same horizontal sign. If only horizontal steps occur and the singleton letters include both types, deleting two consecutive unlike singleton letters in their cyclic list suffices. If all singletons are alike, a zero mark must occur. Delete a singleton and leave the opposite letter in one zero mark. If all symbols are zero marks, leave opposite letters in two of them. These changes give the required vectors. Unchanged zero marks contribute nothing.

For $`W\ne0`$ we need an interval of the walk of displacement $`W/2`$. This is the two-function [Hobby–Rice theorem](https://doi.org/10.1090/S0002-9939-1965-0178292-5) on the signed horizontal and vertical velocities. For completeness, divide the parameter interval of length one into three lengths $`z_1^2,z_2^2,z_3^2`$ for $`z`$ on the unit sphere in three dimensions. Weight each piece's displacement by the sign of $`z_i`$. The resulting continuous odd map to the plane vanishes somewhere by Borsuk–Ulam. Up to reversing all signs, the negative part is a single interval, giving the assertion.

Negate the steps in that interval to obtain zero signed total. We convert the two cuts into one-link deletions. A whole step changed at a vertex cut is removed from the signed total and, if vertical, replaced by a free horizontal unit. When the cut is at the midpoint of a step, that step had signed contribution zero, and changing it has only the replacement effect. Steps strictly between the two deletions have their signs flipped as required. The starting sign is immaterial.

If $`Y`$ is odd we can choose one cut at a vertex and one at the midpoint of a vertical step. Indeed the horizontal separation is integral and the vertical separation is half-integral. If both cuts are interior to parallel vertical steps, slide them together in the coordinate plane until one reaches an endpoint. With perpendicular steps the horizontal cut must already be at a vertex. Change the midpoint symbol and either incident nonzero step at the vertex distinct from the midpoint step. If the latter is horizontal, make the two horizontal errors agree. If vertical, cancel the two free horizontal contributions, leaving one unit of vertical error. If only one nonzero step exists, it is vertical and we can simply delete a whole zero mark.

If $`Y`$ is even, first erase consecutive opposite steps, also cyclically, until no such pair remains. This preserves $`W`$. Apply the interval argument to this reduced walk. Both cuts can be chosen at vertices since their displacement is integral in both coordinates. For parallel steps slide to endpoints as above. Reinserted excursions have displacement zero, so at either cut we can use either incident step of the reduced walk by placing the cut immediately beside that step in the original walk. The cuts are distinct as cyclic positions since $`W\ne0`$.

If there is a horizontal choice at one cut and a vertical choice at the other, use them and cancel the horizontal errors. Otherwise both cuts see just the same axis. At each cut the walk then goes straight, so either sign of the removed step's error is possible by choosing inside or outside the interval. For horizontal steps choose equal errors, for vertical steps opposite errors and equal horizontal replacements. These choices can be made on distinct steps. In fact a shared incident edge requires one of the complementary intervals to have just one step. In the horizontal case this already gives $`W=(\pm2,0)`$. In the vertical case take the shared step at one cut and the next step along the walk at the other cut, giving opposite errors. This proves the required disjoint-crossing obstruction.

## Controlling overlapping crossings

For a fixed $`B`$ with $`q`$ crossings, one whole crossing and any even number of the $`s-q`$ untouched $`A`$ links give $`\lvert V\rvert=e=\lvert d-a\rvert`$. If $`e\ne0`$ we know $`e\ge2`$ and cannot have $`2e-4\le s-q`$, since choosing that many untouched links would give $`2e-2`$ links in total. Consequently

```math
h=\min(a,2d-a)\le (t+q-5)/2\qquad(a\ne d).
```

Now suppose two $`B`$ links cross a common $`A`$. Translate their starts to $`0,\ell`$, with $`5\le\ell\lt 2d`$. Among the $`A`$ links let $`C`$ be the set in $`(\ell,2d)`$ and $`U`$ the set in $`(\ell+2d,r)`$. Write $`c,u`$ for their sizes. We may take any **odd** positive number from each and use both $`B`$ links. The two orders are

```math
B_0,B_\ell,C',U'
\quad\text{and}\quad
C',B_0,B_\ell,U'.
```

Use the shifted top pairing (index one with two) and unshifted bottom pairing (zero with one). This is connected. The two orders pair the successive members of each odd list alternately. Specifically the first member of $`C'`$ pairs on top with $`B_\ell`$ and the last pairs on the bottom with $`B_0`$. The last member of $`U'`$ pairs on top with $`B_0`$ and the first pairs on the bottom with $`B_\ell`$. Hence the two alternating paths form one cycle. Its length on $`2m`$ links is $`r+2m-2\ell`$, since the two coefficients of each selected $`A`$ cancel and the shift $`2d`$ cancels between the $`B`$ links.

If $`u\ge1`$, every even sum from two up to at least $`c+u-2`$ is attainable for these list sizes. Thus necessarily

```math
2\ell-4\gt c+u-2.
```

Indeed equality or the opposite inequality would allow $`2\ell-4`$ members of $`A`$ and give $`r-2`$.

Here $`u\ge1`$ automatically. An open interval of length $`\ell+2d\le4d-1`$ contains at most $`\lceil(4d-2)/5\rceil\le d-1`$ of the $`A`$ links by spacing, and $`s\ge d`$. None is at an interval endpoint. Furthermore $`c+u\ge s-2\lceil(\ell-1)/5\rceil`$, by applying spacing in the two exclusive intervals. Hence $`12\ell\gt5s+4`$. In particular at most five $`B`$ links can cross a fixed $`A`$, since their starts are within an interval of length $`2d`$ and their gaps exceed $`5s/12`$.

Take the least spacing $`L`$ of two same-class links crossing a common opposite-class link, minimizing over both roles. Such links exist by the preceding disjoint-crossing argument. Suppose $`L\le t/2`$, so $`t\ge10`$. Apply the two-link calculation to this pair, exchanging roles if needed. Each exclusive interval has length $`L`$ and contains at most one opposite-class link, since two would have a common crossing at smaller spacing. Thus $`c+u\ge t-2`$. We still have $`u\ge1`$ in the exchanged case, since each $`A`$ has at most five crossings and adding the other exclusive interval loses at most one more $`B`$. This forces $`2L-4\gt t-4`$, a contradiction.

We have $`L\gt t/2`$. A fixed $`B`$ cannot have $`q\ge4`$ crossings. Otherwise, apart from the possible central one, some side has $`j\ge\lceil(q-1)/2\rceil\ge2`$ of them. The furthest from that end of the interval has

```math
(t+q-5)/2\ge h\ge 1+(j-1)L\gt 1+t/2+5(j-2),
```

which contradicts $`q\le 2j+1`$. Hence $`q\le3`$ and every noncentral $`h`$ is at most $`t/2-1`$. In either role, two crossings on the same side would now have spacing less than $`L`$.

The required noncentral crossing now implies $`t\ge4`$. If $`t=4`$ then the bound on $`h`$ forces $`q=3`$, so some $`B_0`$ crosses at $`1,d,2d-1`$. Spacing gives $`d\ge6`$. Keep $`B_0`$, the two extreme crossings and $`2d-9`$ untouched $`A`$ links, possible since $`s-3=2d-7`$. The three initial links change order from $`B_0,A_1,A_{2d-1}`$ to $`A_1,A_{2d-1},B_0`$. Use unshifted top and shifted bottom pairings. The first two links in top order pair on top, and the first and third pair on bottom. The remaining alternating path connects the two extreme $`A`$ links through all the untouched ones. Thus this is one circuit with $`V=2-d`$, on $`2d-6`$ links, giving length $`r-2`$.

### At most one exception near either end

Suppose $`2\le a=h\lt d`$ for a crossing at $`B_0`$. Here $`t\ge6`$ and $`s\ge7`$. Indeed $`s=t=6`$ would require $`d=6`$, $`a=2`$ and three crossings at $`B_0`$. The central crossing would be only four steps from $`a`$.

For each other $`B_z`$ with $`0\lt z\lt r`$ we have $`z\gt h`$, since otherwise the two would cross the same $`A_h`$ at spacing less than $`L`$, or would use the same top site as $`A_h`$. Consider links of $`A`$ crossing neither $`B_0`$ nor $`B_z`$. There are at least $`s-6`$. Suppose one has coordinate in $`(z+2d,r)`$, so $`z+2d\lt r`$. The available links are in that interval and, if $`z\gt2d`$, in $`(2d,z)`$.

Select an odd number from $`(z+2d,r)`$ and an even number from $`(2d,z)`$, interpreting the latter as empty if necessary. Together with $`A_h,B_0,B_z`$ this gives one crossed pair and an ordinary $`B`$ with positive sign when starting at $`B_0`$. Thus $`V=h-d+d=h`$. We can take any positive odd total up to $`s-7`$ in the two intervals, since prescribing the parities can lose at most two at the upper end. More explicitly if the population is $`M`$, the largest allowable odd sum is at least $`M-2`$, and is at least $`M-1`$ when $`M`$ is even. For $`h=2`$ take one. For $`h\ge3`$ take $`2h-5\le t-7`$. These choices give $`2h`$ or $`2h-2`$ links and are impossible.

Consequently every $`A`$ crossing neither of two such exceptional $`B`$ links must precede the second in cyclic order from the first. Reversing their roles places it in the disjoint opposite interval. At least one such $`A`$ exists since $`s\ge7`$. This proves uniqueness near the first end. Reflecting the two coordinates by $`(x,y)\mapsto(-y,-x)`$ interchanges $`a`$ and $`2d-a`$, giving uniqueness near the other end.

## Finite checks

Run from the repository root with Python 3.

```sh
python3 research/erdos-gyarfas-conjecture/verify_two_ring_offsets.py
```

The planar selection check examines all linear lists of singleton letters and crossed pairs with contributions $`0,\pm(d-1)`$ of total link counts six through twelve, excluding the one-letter alphabets with no pair. There are respectively 545, 4,919, 44,285 and 398,579 such lists. It tests all links or deletion of two, using the actual singleton contributions left when a mark is broken. A separate check of the common-crossing formula tests all 121 ordered pairs of odd list sizes through 21.

The finite ring search uses a completely arbitrary perfect matching on two labelled rings. Rotate so the image of zero is zero. Take the least cyclic distance between images of consecutive sites, minimizing over **both** the permutation and its inverse. Exchanging rings and reflecting as needed lets this distance be the image of one. All other adjacent pairs in either order must respect the minimum. Try all its possible values and extend in top order. Zero bottom differences are excluded. At each step check all two-link cycles through the new link and all four-link cycles through it. In the latter check each ring has two choices of alternate gaps on the four sites. The two resulting pairs of arcs form one circuit exactly when the pairings differ. Nothing about longer cycles or the order bound of any other search is used.

| Ring size | Number of retained prefixes from length two on | Largest retained length |
| --- | ---: | ---: |
| 6 | 1 | 2 |
| 10 | 2 | 2 |
| 18 | 15 | 4 |
| 34 | 446 | 7 |
| 66 | 355,075 | 11 |

In particular the two- or four-link test suffices throughout this range. No enumeration claim is made above it.

## Remaining obstacle

Overlapping reversals can break connectivity. For instance, for the orders $`(0,1,2,3)`$ and $`(1,2,0,3)`$, top pairs $`01,23`$ and bottom pairs $`20,31`$ give a cycle, but the two complementary choices both use the pairing $`12,30`$. The signed-length argument for disjoint crossings cannot be applied indiscriminately. The larger challenge is to handle arbitrary link patterns between different rings, and then to dispense with the equality assumption on the missing turns altogether.
