# Rounding the balancing cut polymatroid at a cubic maximum cut

Fix a maximum cut in a connected simple triangle-free cubic graph $`G`$. Write $`\chi_v\in\{-1,1\}`$ for its signs, $`\chi(S)=\sum_{v\in S}\chi_v`$, and $`d(S)=|\delta_G S|`$. There are $`a`$ positive and $`b`$ negative monochromatic edges. Swap signs so that $`a\ge b`$, set $`\tau=a+b`$ and $`r=(a-b)/3`$, and write $`P`$ for an independent pool of clean positive defect endpoints. Counting degrees gives $`\chi(V)=2r`$. The pool construction guarantees $`|P|\ge r`$ and changing the signs of any $`r`$ of its members gives a bisection whose monochromatic components are trees on at most three vertices. [Physical construction of the pool and the five-flow criterion](FIVE-PERFECT-MATCHINGS-ON-THE-MONOCHROMATIC-COMPONENT-QUOTIENT.md).

The physical shores determining fractional feasibility and integral rounding can all be captured on one contraction minor of order bounded in terms of $`\tau`$ in a smallest counterexample. When fractional selection is possible but every integral selection in the pool fails, two minimizing shores have at most one edge between their exclusive parts. With one edge their four boundary widths obey prescribed congruences modulo five.

## The projected rank before rounding

Define an integer cut function and its projection onto the candidates by
```math
 g(S)=\frac{5\chi(S)+3d(S)}2,\qquad
 m(X)=\min_{S\subseteq V}\bigl(g(S)+5|X\setminus S|\bigr)
 \quad (X\subseteq P).
```
Cubic parity gives $`d(S)\equiv |S|\equiv\chi(S)\pmod 2`$. By using the complementary shore and the total $`r`$, the necessary and sufficient physical five-flow inequalities $`5|\chi(S)-2|J\cap S||\le3d(S)`$ for an $`r`$-subset $`J`$ are equivalent to $`5|J\cap S|\le g(S)`$ for all $`S`$. The same conversion holds with a real vector $`x`$ of total $`r`$ in place of the indicator of $`J`$.

The function $`m`$ is nondecreasing, has increments between zero and five, and is submodular. For the last assertion choose minimizing shores $`A,B`$ for two candidate sets $`X,Y`$, respectively. Their intersection and union are admissible at $`X\cap Y`$ and $`X\cup Y`$. The slack from the penalty terms is nonnegative since each indicator of a candidate lying in its demand set but outside the chosen shore is a directed edge cut on the two membership bits. The cut-function slack is exactly
```math
 g(A)+g(B)-g(A\cap B)-g(A\cup B)=3e(A\setminus B,B\setminus A).
```
Each evaluation of $`m`$ is a minimum cut problem. Orient the physical edges arbitrarily, put capacity three on each oriented edge, and assign the linear vertex weight $`(5\chi_v-3\mathop{\mathrm{div}}\mathbf1_v)/2`$ to membership in the source shore, with divergence meaning outdegree minus indegree. The sum of the oriented cut capacity and the vertex weights equals $`g(S)`$. Each signed vertex weight is a source or sink arc up to an additive constant. A capacity-five arc from the source to each member of $`X`$ supplies the penalty.

**Fractional feasibility.** There exists $`0\le x\le1`$ of total $`r`$ with $`5x(P\cap S)\le g(S)`$ on every physical shore if and only if
```math
                        m(\varnothing)=0,\qquad m(P)=5r.
```
Indeed the physical upper bounds and caps imply $`5x(X)\le m(X)`$ by the projection formula. Conversely, using $`X=P\cap S`$ recovers the physical upper bound, and the singleton constraints enforce the caps since $`m(\{v\})\le5`$. The tests are necessary by taking the empty and full shores in the projection. When they hold, order $`P`$ arbitrarily and give each candidate one fifth of the increment of $`m`$ when it is added along this chain. Submodularity bounds the sum of its increments on every subset by the value of $`m`$ there. The chain ends at total $`r`$.

**Integral selection.** Under the fractional tests set $`R(X)=\lfloor m(X)/5\rfloor`$. A subset $`J`$ satisfies all physical upper bounds exactly when $`m(J)=5|J|`$. For sufficiency, monotonicity and the increment bound give $`m(X)\ge m(X\cap J)\ge m(J)-5|J\setminus X|=5|J\cap X|`$ for every $`X`$. Necessity is the projected inequality at $`J`$ and the competitor $`S=\varnothing`$. The rounded function $`R`$ is normalized and nondecreasing, with all increments zero or one. If it is submodular, it is a matroid rank function and an integral five-flow selection follows. Explicitly the greedy increments along a chain are themselves zeros and ones and obey the subset inequalities for $`R`$. Their support has size $`R(P)=r`$ and meets the physical bounds. This gives a sufficient test on arbitrary overlapping shores.

## Every rounding obstruction has a sparse physical crossing

Suppose the fractional tests pass and every $`r`$-subset of $`P`$ fails. The preceding result forces $`R`$ to violate a submodular square. Thus for some $`X\subset P`$ and distinct $`i,j\in P\setminus X`$, the ranks of $`X,X+i,X+j`$ are the same, and $`X+i+j`$ has rank one greater. Here $`X+i`$ means $`X\cup\{i\}`$. This is the only possible negative square because increments lie in $`\{0,1\}`$ and the square inequalities characterize submodularity by diminishing returns.

Take **any** minimizing shores $`A,B`$ for $`u=X+i`$ and $`v=X+j`$, respectively. One has $`i\in A\setminus B`$ and $`j\in B\setminus A`$. For example, omitting $`i`$ from $`A`$ would add five to a competitor for $`m(X)`$ and raise the rank; including $`j`$ in $`A`$ would make the same shore a competitor of unchanged value at $`X+i+j`$. Write $`h=X+i+j`$ and $`s_Y=m(Y)\bmod5`$, choosing least nonnegative residues. The integer slack $`D`$ satisfies
```math
  3e(A\setminus B,B\setminus A)\le
  D=m(u)+m(v)-m(X)-m(h)=s_u+s_v-s_X-s_h-5\le3.
```
Consequently the private parts have at most one edge between them. If there is one, $`D=3`$ and $`(s_u,s_v,s_X,s_h)=(4,4,0,0)`$. Equality throughout uncrossing makes $`A\cap B`$ and $`A\cup B`$ minimizers at $`X`$ and $`h`$, respectively. Since $`g(S)\equiv-d(S)\pmod5`$, the corresponding original widths satisfy
```math
 d(A)\equiv d(B)\equiv1,\qquad d(A\cap B)\equiv d(A\cup B)\equiv0\pmod 5 .
```
When the private parts have no connecting edge the same slack and residue formula applies. In particular, under the two fractional tests, excluding the displayed membership, slack and residue patterns for all minimizing shore pairs suffices for a physical five-flow. A negative square alone does not imply the absence of an integral selection.

## A common physical minor for all projected values

Signed degree counting gives $`3\chi(S)\ge-2b-d(S)`$, hence $`g(S)\ge(2d(S)-5b)/3`$. Every minimizing shore for any $`X`$ has $`g(S)\le m(X)\le g(V)=5r`$, giving
```math
              d(S)\le\left\lfloor5a/2\right\rfloor=:w .
```
In a failed square $`m(u),m(v)\le5r-1`$, giving the improved bound $`d(A),d(B)\le\lfloor(5a-3)/2\rfloor`$.

For a proper nonempty minimizing shore, every connected component on either side contains an endpoint of an original monochromatic edge. For a component $`C`$ containing no such endpoint, signed degree counting gives $`3|\chi(C)|\le d(C)`$. Removing $`C`$ from the shore, or adding $`C`$ from its complement, changes the penalty by zero and decreases the objective by at least $`2d(C)/3>0`$. Connectedness makes the decrease strict.

Now suppose $`G`$ is a smallest counterexample and $`\tau>0`$. Every edge crossing any minimizing shore belongs to some bond of width at most $`w`$ separating original defect endpoints. Indeed, contract the connected components on both sides, choose a spanning tree of the resulting connected graph containing the specified crossing edge, and remove it from that tree. The two new banks are connected and each contains an original endpoint. Their boundary is contained in the boundary of the original shore. Use all $`2\tau`$ endpoints as terminals in the [bounded list of physical terminal bonds](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md#listing-all-bonds-between-two-terminals). Contract the connected components left after deleting the union of the listed boundaries and discard loops. For $`w\ge3`$ the resulting ordinary minor has at most
```math
    w(2\tau-1)B_w\ \text{edges and}\ 1+w(2\tau-1)B_w\ \text{vertices},
```
where $`B_w`$ depends only on $`w`$. If $`w<3`$ the three-edge connectivity leaves no proper minimizing shore. Store the sign sum of each bag and the locations of the original candidates. Every minimizing shore for every $`X`$ is a union of bags. Conversely every union lifts to its exact original cut with the same sign sum. Thus the same labelled minor computes all of $`m`$, including the fractional tests and every possible rounding witness. No upper bound on $`\tau`$ independent of graph order follows here.

## Why projecting before rounding matters

For the unprojected function $`\lfloor g/5\rfloor`$, take any three pairwise nonadjacent physical vertices $`x,y,z`$. The shores $`\{x,y\},\{x,z\}`$ and their intersection and union have respective widths $`6,6,3,9`$. Their residues in $`g`$ are $`4,4,2,1`$, while the unrounded slack is zero. Thus the raw square fails. For an induced cycle of length divisible by five, take each of two adjacent vertices out of the cycle separately. The two resulting paths have width one greater than the cycle length, and the intersection and union have width equal to the cycle length. The cut slack is three, but the raw rounded square again fails. Neither raw example guarantees that the shores minimize the projected objective.

The [exact checker](verify_balancing_polymatroid_rounding.py) computes every projected minimum on the Petersen graph, checks the physical cut and residue identities, and gives coverage polymatroids illustrating that a rounded negative square may coexist with either outcome of integral feasibility.
