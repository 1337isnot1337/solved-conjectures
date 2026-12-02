# A purely atomic crescent limit with unique center distances has at most three atoms

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). This is the purely atomic counterpart of the [finite-shell rank budget](finite-shell-rank-budget.md).

**Proposition.** Suppose a compactly supported planar weak limit of normalized crescents is purely atomic. If every nonzero distance between its atoms is realized by just one unordered pair of atoms, then the limit has at most three atoms. More generally, any atom all of whose incident distances are globally unique among atom pairs has mass at least 2/11, unless it is the only atom. No assumption on the center geometry besides uniqueness is made; repeated center distances remain possible.

## Isolated pair types give universal rank caps

Use the joint limiting measure of normalized color rank and actual distance, counting each edge with mass equal to the reciprocal of the square of the original size. Its rank marginal has density u on the unit interval. Its distance marginal is the corresponding half of the limiting ordered-pair law.

If a center distance is unique to one pair of atoms of masses a and b, the mass at that distance is ab, and it lies at normalized ranks at most min(1,3 min(a,b)). To check the cap, choose disjoint shrinking point groups tending to the two atoms and carrying their full limiting masses. Up to a vanishing relative error these groups give all the pair mass in a shrinking neighborhood of the prescribed distance. This holds even with infinitely many centers: the limiting distance mass from all other pair types has no atom at this exact distance. A single color can cover at most three times the smaller group size of the direct type, because any vertex has at most three neighbors at one distance. A color with rank above the claimed cap by a fixed positive margin must therefore use a positive linear number of other edges. Over all colors, the pair mass of those other edges is negligible as the distance neighborhood shrinks. Taking the margin to zero proves the rank support claim.

If all distances incident to an atom of mass a are globally unique, their peaks are disjoint and carry total mass a(1-a). All are supported on ranks at most min(1,3a), whose total mass is at most 9a squared over two. Therefore a is at least 2/11. This works for countably many incident peaks by summing nonnegative masses. In the globally unique case each atom has this bound, so the number of atoms is at most five.

## Five atoms are impossible

Write p1 and p2 for the largest and second-largest masses. The mass bound gives p1 at most 3/11 and p2 at most 5/22, the latter since the other three masses together are at least 6/11 and p1 is at least p2. All cross-atom pair mass has rank at most 3p2. But this mass is at least (1−p1)/2, since the sum of squared masses is at most p1. The capacity is strictly too small:
```math
(1-p_1)/2\ge 4/11 \gt (9/2)(5/22)^2\ge (9/2)p_2^2.
```

## Four atoms are impossible

Write the masses in decreasing order as p1, b, c, d, and set a=2/11. Fix b. Moving c−a and d−a to p1 only increases the sum of squared masses, since the recipient is initially at least as large as either donor. Therefore the total cross-atom pair mass is at least that of the four masses (1−2a−b, b, a, a), which is
```math
L(b)=b(1-2a-b)+2a(1-2a)+a^2 .
```
All these cross-atom edges fit into rank at most 3b, so L(b) is at most 9b squared over two. In fact this forces b above 17/60: the concave quadratic L(b)−9b squared over two is positive at a and 17/60, with values 24/121 and 2821/871200 respectively. Hence c is below 1−2(17/60)−a=83/330.

Now use only pairs with an endpoint in one of the two smaller atoms. Their total mass is
```math
W(c,d)=(c+d)(1-c-d)+cd ,
```
and they all have rank at most 3c. For a at most d at most c at most 83/330, the derivative of W in d is 1−c−2d, which is positive. The mass is therefore at least W(c,a). But W(c,a)−9c squared over two is another concave quadratic, positive at both a and 83/330 (values 14/121 and 131/19800). Thus W(c,d) exceeds the capacity 9c squared over two, a contradiction.

The restriction is on macroscopic *center* distances. It does not assert at most three vertices in a crescent and does not rule out atomic limits with four or more centers and repeated macroscopic distances. For finite such supports, a useful necessary bound at a repeated distance is obtained by covering its atom-pair graph by vertices: a cover of total atom mass w permits at most rank 3w, by summing the degree cap at its chosen clusters. The same limiting argument gives this bound even when the peak has more than one pair type.
