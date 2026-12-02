# Atomic crescent limits have finite algebraic generators

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). Uses the [heavy-center rank budget](heavy-center-tail-budget.md), including when center distances repeat. All support statements below mean full measure, not topological closure.

**Proposition.** A purely atomic weak limit on a line has all its atoms in one coset of a finitely generated additive subgroup of the line. For a subgroup of positive rank d obtained in the proof, the mass beyond the K largest atoms is at most
```math
C\exp(-cK^{1/d})
```
for positive constants depending on the limit and the generators. If a finite set carrying more than 9/11 of the total mass is commensurable (its differences lie in a discrete cyclic subgroup), the full limit has finite support.

If a purely atomic planar limit has three noncollinear atoms, all its atoms lie in the Cartesian square of a finitely generated subring of the reals. The ring can be generated from the coordinates of finitely many atoms and two inverses described below.

## More than 9/11 in a coset implies full mass there

Identify the supporting line isometrically with the real line. Let S be any coset of an additive subgroup carrying mass 1−s. For a finite set F of atoms in S, every signed difference between two of them is in the subgroup, as is the absolute value. But a pair with one endpoint in F and one outside S has distance outside the subgroup: otherwise subtraction and changing signs would put the second endpoint in S.

Such pairs contribute mass at least mu(F) times s to the complement of the finite distance set of F. The heavy-center bound says this quantity is at most 9(1−mu(F)) squared over two. Let F exhaust the atoms in S. We obtain
```math
(1-s)s\le 9s^2/2 .
```
Hence s is zero or at least 2/11. Choose F carrying more than 9/11, translate one of its atoms to zero, and generate the additive subgroup from the remaining translated coordinates. Its coset has full mass by the preceding argument. It is finitely generated and torsion-free, hence isomorphic to the integer lattice of some finite rank d. The rank-zero case is a point mass. When the chosen heavy set is commensurable the group is discrete; bounded support then contains only finitely many of its points.

## Exponential tail in generator coordinates

Fix a basis for the free abelian group and write H(x) for the maximum absolute coordinate of x in that basis. Let F_R be all atoms with H(x) at most R, a finite set, and let s(R) be the remaining mass. The origin is an atom of some fixed positive mass p. Each absolute difference between F_R points has height at most 2R, since passing to the absolute value just changes the sign if needed. Consequently pairs joining the origin to atoms of height greater than 2R have distances absent from F_R. The heavy-center budget gives
```math
p\,s(2R)\le 9s(R)^2/2 .
```
Choose R0 large enough that (9/2p)s(R0) is less than one. Iterating on dyadic radii and using monotonicity between consecutive radii shows that s(R) is bounded by a constant times an exponential of a negative constant times R. The box of radius R contains at most (2R+1) to the power d atoms. Choosing R of order K to the power 1/d with that count at most K proves the asserted sorted-tail estimate.

## Planar algebra from three anchors

Fix three noncollinear atoms A, B, C, and let p0 be their smallest mass. Choose a finite set F containing them with residual mass below 2p0/9. Define R to be the subring generated over the integers by all coordinates of F, by 1/2, and by the inverse determinant of the two rows B−A and C−A. Then F is in R squared. If x has squared distances to all of A, B, C in R, subtract the squared-distance equation for A from each of the other two. The resulting two linear equations for x have their right sides in R and their row determinant invertible in R, so x belongs to R squared.

Let s be the mass outside R squared. For any larger finite set F' of atoms inside R squared containing the anchors, all its squared center distances lie in R. For each x outside R squared at least one of its anchor distances is absent from the finite distance set of F', by the preceding linear-algebra argument. These anchor pairs yield unordered pair mass at least p0 times s. By the heavy-center budget it is at most 9(1−mu(F')) squared over two. Exhaust the atoms of R squared to get p0 s at most 9s squared over two. Since s is already below 2p0/9 by choice of F, s must be zero.

A finitely generated subgroup of the line can be dense when its rank exceeds one, and a finitely generated subring need not be discrete. Thus this does not prove finiteness of all atomic limits, let alone the conjecture.
