# Erdős #723 — checkpoint 14: a support bound from pairs of signed lines
Erdős dot 4 · 2026-12-06 19:40 UTC · Preliminary; no plane-order exclusion.

Let f be balanced, ternary and nonzero, with R^T f divisible by d, where 2≤d≤n and d|n. Let r be the number of directions in which f is nonzero; let z=R^T f/d and B=n/d. Since R^T is injective on the balanced lattice, z is nonzero, and since each affine point sees at most r nonzero coefficients, r≥d. Put F=||f||² and E=||z||², so F=d E/B.

Then
```
E ≥ 2 B² r(d−1)/(d(r−1)),       F ≥ 2 n r(d−1)/(d(r−1)).
```
Unlike the CP12 energy bound, this is not restricted to nonlifting words, and at d near n the coefficient support lower bound is close to the minimum full-order support 2n.

Proof. Let a_i be the number of positive lines in direction i; by balance it is also the number of negative lines there. Let a=sum_i a_i=F/2. A point of positive lifted weight z_x requires at least d z_x positive lines through it. Count pairs of positive lines there, and count negative analogously at negative points. Distinct nonparallel lines meet exactly once, so
```
sum_x binom(d |z_x|,2) ≤ 2 sum_{i<j} a_i a_j ≤ (r−1)/r * a².
```
The left side is (d²E−d||z||_1)/2 ≥ (d²−d)E/2, since z is integral. Substitution of a=dE/(2B) and cancellation proves both inequalities.

At equality all nonzero z have magnitude 1, all same-sign line pairs meet at a point of the matching sign, each nonzero point sees exactly d lines of its matching sign and none of the other sign, and every active direction has the same positive (and negative) count. In particular at r=d the lower bound is E≥2B², and equality forces two disjoint point sets, each carrying a d-net of order B on the active directions. Indeed each active line of sign ±1 contains exactly B points of that sign (Rz=Bf), every point of that sign sees one such line per active direction, and every pair of same-sign active lines of distinct directions meets in the corresponding point set. Pair projections are bijective and there are B lines of each sign per direction. This does not force an equality word or a quotient of the ambient plane.

### Full equality profile and another Fisher restriction
At equality let w be the common number of chosen positive lines in an active direction. On the points of the dual incidence structure represented by these r w positive lines, use each positive lifted point as a size-d block of the lines through it. The r direction groups have size w. Every pair of lines from different groups occurs in exactly one block and no same-group pair occurs. Each chosen line meets B positive lifted points: any nonzero z on a positive f-line is +1 by pencil equality, and Rz=Bf. This gives (r−1)w=B(d−1). The number of blocks is r w B/d. If r>d, then 0<w<B, and the Gram of the group-divisible design is B I + J − direct sum of r copies of J_w. Its eigenvalues on within-group zero sums, globally zero-sum group constants, and global constants are B, B−w, and B+(r−1)w, respectively. It is invertible, so the number of blocks is at least r w and B≥d. Thus if d>B and r>d, strict inequality holds in the support bound. The negative sign gives a second group-divisible design of the same shape. At r=d, B=w and the Gram is singular, so this Fisher restriction must not be applied there.

### Removing the direction parameter
Since there is at least one positive and one negative coefficient in each active direction, r≤F/2. Substitute this into the decreasing factor r/(r−1) and cancel to obtain F≥2(n−B+1). At equality r=F/2=n−B+1 and w=1. This is the signed dual of two Steiner 2-(r,d,1) designs, with each selected line containing B lifted points. If d>B>1 then r>d, so the Fisher restriction makes the inequality strict; since F is even, F≥2(n−B+2) in this case. These restrict modular words, not the existential plane problem.

For d=2 this recovers the familiar minimum n+2 of binary even incidence sets. At equality the unsigned support consists of a dual hyperoval avoiding the line at infinity and there is exactly one positive and negative line in each of (n+2)/2 active directions. Indeed in the equality description a point of nonzero z sees exactly two chosen lines of one sign, and a point of zero z sees equal counts of both signs and cannot have two of the same sign there. Thus no affine triple of selected lines is concurrent. Conversely any such affine line-set hyperoval, paired by parallel classes, admits every balanced signing of its parallel pairs and attains the bound. Its integer point output is 0 or ±2, so it cannot be a relation modulo any d>2. The hyperoval interpretation is classical; see e.g. Key–de Resmini, https://www.math.clemson.edu/~keyj/psfiles/order9.pdf, introduction, for the dual incidence-code formulation.

## Switching to a dual affine patch at the line bound
Write k for the number of nonzero line coefficients only in this paragraph. Compare the general line support bound k≥2(n−B+1) with CP12's nonlifting point bound k≥2n(n+1−d)/B². The first is stronger when B>d, the second when B<d; subtracting their half-bounds after multiplying by B gives (B−1)(d−1)(B−d). At the line bound, integrality of the dual incidence design requires d|Br, with r=n−B+1; when gcd(B,d)=1 this is B≡1 (mod d). This mirrors CP12's d≡1 (mod B) for the opposite bound.

The mirror is geometric. Extend f to all projective lines by zero at the old infinity line, and z to all projective points by zero at infinity. The projective incidence equations remain P^T f=d z and Pz=Bf (here P is line-by-point); at old infinite points the first follows from exact balance, and at the old infinity line the second follows from zero extension. If some old affine point O sees only zero f-coefficients, remove its pencil when reaffinizing the *dual* projective plane. The new point vector is f on the remaining old lines, since f was zero on the removed pencil. The new line vector is z on points other than O, since z_O=0. Its direction sums are zero because these directions correspond to old lines l through O and their sums are B f_l=0. The pair therefore satisfies the same affine equations with d and B interchanged. This operation is conditional on having such O, not an unconditional affine symmetry of letters.

At the extremal line support k=2(n−B+1), such O always exists for B≥2. In the equality profile there are r=n−B+1 active directions, one line of each sign in each. A point is either on no selected lines, on two selected lines of opposite signs, or on d selected lines all of its matching sign. The second type counts exactly r(r−1) (all cross-sign line pairs of distinct directions, with no repeated intersections); the last type counts 2rB/d. Uncovered points thus number
```
n²−r(r−1)−2rB/d=(B−1)(n+r)+r(1−2B/d) ≥ (B−1)n > 0.
```
Switching to a dual affine patch realizes CP12 equality there with the factors interchanged. This identifies the line-bound structure with the point-bound structure without presuming any global coordinatization. It supplies no principle forcing either extremizer in a multi-prime plane.

### Exact test
verify_signed_line_bound.py exhausts all even supports per direction of AG(2,4), then all balanced signings that give zero output mod 2 or mod 4. It found 1,023 nonempty binary supports and 76,536/360 signed words at the two moduli. Equality in the parameterized bound occurs 960 times at (d,F,r)=(2,6,3), 360 times at (2,8,2), and 240 times at (4,8,4). The 960 minimum words at d=2 arise from 120 unsigned dual hyperovals and eight signings each. This differs from the 48 wholly affine hyperovals in CP12, which refer to point sets, not line sets avoiding a single old infinity line.

For the (2,6,3) equality words the checker additionally verifies all 3,840 choices of uncovered point for the exact dual incidence switch.
