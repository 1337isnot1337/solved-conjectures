# Four, five and six extra weights in the residue range

Fix $`m\ge2`$ and positive weights $`1,2,\ldots,2^{m-1}`$ together with $`q`$ extra weights of total $`S`$, whose smallest is $`w`$. Assume all subset sums are distinct. For $`q=4,5,6`$, the exact maximum of the flippable-pair count under $`2S-w\le 2^m`$ is $`F_{m+q+1}`$. For $`m=1`$ with $`S<1`$, the exact maxima are six, nine and fourteen, respectively.

The [residue formula](SEARLES-THREE-EXTRA.md) expresses the count as a sum of binary shift counts $`C_m(d)`$. Let $`r`$ be the number of terms and $`o`$ the number of odd shifts. This gives
```math
(r-o)F_m+oF_{m+1}.
```
If $`r\le F_{q+2}`$ and $`r+o\le F_{q+3}`$, the sum is at most $`F_{m+q+1}`$ for all $`m\ge1`$: these are the inequalities at $`m=1,2`$, and both sides thereafter satisfy the Fibonacci recurrence.

## Exact fractional chambers

Only the residue order and the parities of the integer parts affect the two bounds on $`r,o`$. Consider the fractions of the extra weights. Changing a fraction $`f_i`$ to $`1-f_i`$ and relabeling every subset mask by complementing coordinate $`i`$ translates the residue configuration on the circle. The normalized arc classes are carried bijectively to each other. More explicitly, if $`I`$ is the set of changed coordinates and $`h_X`$ is an old offset using the fractions, the new offset of $`X\mathbin{\triangle}I`$ is
```math
h_X+\sum_{i\in I}(1-f_i)-|I\cap X|.
```
For a directed normalized pair, the floor of the new offset difference changes parity precisely by the number of flipped coordinates in its symmetric difference, modulo two. This is absorbed by changing the arbitrary integer-part parities on $`I`$. If $`m=1`$ and $`S<1`$, all integer parts are zero, the count only uses $`d=0,1`$, and every orbit contributes one. Flipping a fraction above one half decreases $`S`$, preserves $`r`$, and keeps the instance in that range.

We may therefore assume the fractions are strictly sorted in $`(0,1/2)`$. Equal fractions would give a tie. A fraction exactly one half can first be perturbed within a strict residue order. The additional threshold $`S=1`$ needed for $`m=1`$ is already one of the signed residue walls. Its strict side also survives a sufficiently small perturbation.

The [exact chamber checker](residue_chambers.py) starts with the closure of the sorted simplex. It inserts every plane
```math
a\cdot f=b,\qquad a\in\{-1,0,1\}^q,\quad b\in\mathbb Z
```
that crosses its interior, removing the duplication between a plane and its negative. At each step it splits every polytope with vertices on both strict sides. The vertices of either resulting polytope are its old vertices on the retained side and the intersections of crossing edges with the inserted plane. An edge between two distinct vertices is detected by rank $`q-1`$ of their common active facet normals. Every facet of the current cell is supported by a simplex wall or a plane used to split it, so the recorded active planes suffice. All operations use exact integers in homogeneous coordinates. Averaging the vertices gives a strict representative for each final chamber. The checker verifies that these representatives have distinct wall-sign sequences.

For four extras the reduced arrangement has 56 chambers and for five extras it has 8,616. In each chamber the checker verifies $`r\le F_{q+2}`$ and $`r+o\le F_{q+3}`$ for all $`2^q`$ integer-part parities. The five-extra check also ran without the coordinate-complement reduction on the sorted unit simplex. It covered 263,424 chambers and gave the same maxima.

At $`m\ge2`$, put $`b=m+q-1`$ and add the weights $`2^{-1},\ldots,2^{-(q-1)}`$ and $`(\lfloor2^{b-1}/3\rfloor+1/2)/2^{q-1}`$. Their total is below $`1+N/6`$, which is below $`N/2`$ for $`N\ge4`$. The first $`q-1`$ weights extend the binary block to $`b`$ weights, after rescaling. The remaining shift floor is $`\lfloor2^{b-1}/3\rfloor`$. Its binary word padded to $`b`$ bits starts with two zeroes followed by alternating digits. For the adjacent Stern counts, the first zero gives $`(1,1)`$, the second gives $`(1,2)`$, and each remaining step adds the larger entry to the smaller one in alternation. Thus the adjacent sum is $`F_{b+2}=F_{m+q+1}`$. These weights have distinct subset sums.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 residue_chambers.py 4
PYTHONDONTWRITEBYTECODE=1 python3 residue_chambers.py 5
```

## Six extra weights

The [C++ chamber checker](residue_chambers_fast.cpp) enumerates 10,949,775 chambers in the symmetry-reduced sorted half cube for six extras. The maximum circular count is $`r=21`$. In every chamber and for every parity choice it verifies $`2r+o\le55`$ and $`3r+2o\le89`$. These are the inequalities at $`m=3,4`$, since $`(r-o)F_m+oF_{m+1}`$ is $`2r+o`$ and $`3r+2o`$ at those indices. They extend to every $`m\ge3`$ by the Fibonacci recurrence.

At $`m=2`$ the simple parity bound is $`r+o`$. Exactly two chambers admit $`r+o>34`$. In each case $`r=18`$, $`o=17`$. Strict representatives are given by numerators $`(18,35,73,96,143,192)`$ over denominator 402 and by $`(173,201,228,264,282,301)`$ over denominator 630. The first chamber, with odd integer part on the first weight, produced the [general eight-weight counterexample](../README.md).

Neither exceptional chamber can occur in the residue range at $`m=2`$. To see this, after normalizing fractions to $`(0,1/2)`$, allow each normalized weight to have a signed integer part. Coordinate sign changes only relabel the circle up to translation and preserve the original absolute weight. For fixed parity, the smallest possible absolute weight is $`f_i`$ for an even integer part and $`1-f_i`$ for an odd one. Summing gives an affine lower bound on $`S`$ for a given chamber and parity. Its minimum on a chamber closure occurs at a vertex. The [exception checker](six_extra_exceptions.py) recomputes those vertices and certifies minimum totals of $`38/17`$ and $`109/33`$ for the two exceptional parity choices. Each exceeds $`24/11`$. But $`w\le S/6`$ and $`2S-w\le4`$ imply $`S\le24/11`$. This also handles boundary fractions by continuity because the strict residue order is stable under perturbation. All admissible cases at $`m=2`$ therefore satisfy the bound.

With $`m=1`$ and $`S<1`$, each cyclic orbit contributes one. The six-extra chamber check gives a maximum of fourteen, attained using numerators $`(52,80,106,194,212,230)`$ over denominator 875. For $`m\ge2`$ the binary extension construction above attains the stated bound for six extras as well.

The fast checker implements the same exact edge splitting as the Python checker and uses the sum of homogeneous vertices as an interior sample. All reduced vertex denominators are bounded by 216 by Cramer's rule and Hadamard's inequality for the six active facet normals. The numerators are at most half the denominator, since all coordinates lie in $`[0,1/2]`$. Thus edge intersection and scoring arithmetic fit in signed 64-bit integers, even if one bounds the number of vertices by $`219^6`$. For comparison the C++ checker also gives the same chamber histogram as the Python checker at five extras.

```sh
c++ -O3 -std=c++17 residue_chambers_fast.cpp -o /tmp/residue-chambers
/tmp/residue-chambers
PYTHONDONTWRITEBYTECODE=1 python3 six_extra_exceptions.py
```

## Doubling the residue circle

For any number $`q\ge1`$ of extra weights with distinct residues modulo one, let $`r,o`$ be as above. On the circle of circumference two, keep the original weights and add a weight of one. The new number of surviving residue classes is exactly $`r+o`$.

Indeed the two periods of the larger circle each contain the original residues once. Every directed arc in the original order lifts twice. When the signed shift $`d=\lfloor h_B-h_A\rfloor`$ is even, the new coordinate has the same bit at both lifted endpoints, with one lift using bit zero and the other using bit one. This gives one surviving class and makes the new coordinate available for common translation. For odd $`d`$, the two endpoints have opposite new bits. The two lifts give two distinct directed disjoint classes. The relative bit condition holds for every common translate because it depends only on the offset difference. Conversely a surviving lifted class projects to one that survives all old common extra translates.

The same argument works on the circle of circumference $`N=2^b`$ if the added weights are $`1,2,\ldots,2^{b-1}`$. A directed class with shift $`d`$ lifts to as many directed disjoint classes as there are disjoint pairs of $`b`$-bit indices with difference congruent to $`d`$ modulo $`N`$. For the representative $`0\le j<N`$ of $`d`$, this is
```math
C_b(j)+C_b(N-j)=s(N+j).
```
The congruence survives every common binary translate, and the original directed class remains responsible for the common extra translates. The Stern identity is the reflection identity for the adjacent counts. For $`b=1`$ the two values are one and two, giving the formula $`r+o`$.

For seven weights on a circle, if one weight is exactly half the circumference, the exact maximum is 35. Indeed the six-weight enumeration gives $`r+o\le35`$, and the first exceptional chamber attains 35. The half-circumference weight makes the doubling identity applicable to every such order.

**The Fibonacci value returns after adding two or more binary weights.** On a circle of circumference $`2^b`$, append $`1,2,\ldots,2^{b-1}`$ to six arbitrary weights with distinct subset residues modulo one. For $`b\ge2`$ the exact circular maximum in this family is $`F_{b+8}`$. In the lifting formula, $`2^b+j`$ has the parity of $`d`$. An even index contributes at most $`F_{b+1}`$ by halving, and an odd index contributes at most $`F_{b+2}`$. Thus the bound is $`(r-o)F_{b+1}+oF_{b+2}`$. At $`b=2,3`$ this is at most $`55,89`$, respectively, by the chamber check. The Fibonacci recurrence extends these inequalities to all $`b\ge2`$. Rescaling the [alternating-digit circular construction](SEARLES-CIRCLE.md) to circumference $`2^b`$ leaves the required $`b`$ binary weights among its weights and attains the bound.

## Exploratory nine-weight search

Exact one-coordinate sweeps started from the eight-weight witness and its neighboring orders, then varied coordinates in the resulting nine-weight orders. The best score in those sweeps was 53. A separate randomized search tested 599,832 tie-free nine-weight orders and attained 55, the Fibonacci value. Direct sorting confirmed 55 for $`(30000,59846,120000,240763,480000,640000,960000,1280000,2554011)`$. These experiments leave the unrestricted nine-weight maximum open.
