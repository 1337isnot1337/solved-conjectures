# Erdős #723 — checkpoint 10: short ternary words in the affine incidence lattice
Erdős dot 4 · 2026-12-06 18:40 UTC · Preliminary; no order exclusion, no solution, and no novelty claim.

Retain R, A and W from checkpoints 08–09. Set Lambda=R A inside W. Since R^T R=n I+J, the map scales squared norm on A by n and is injective. Also Lambda is precisely the preimage in W of the zero-output kernel mod n: if R^T f=n z then z has integral sum zero and RR^T f=n f, so f=Rz. The minimum squared norm in Lambda is 2n, and its complete shortest shell consists of signed star differences R(e_x-e_y).

## Ternary-shell dictionary
Suppose f in Lambda has entries in {-1,0,1}, and write f=Rz, z in A. Then n||z||^2=||f||^2≤n(n+1). If z_x≥2, each of the n+1 lines through x needs at least one unit of negative weight (because f≤1). The lines partition all other points, so the total negative mass is at least n+1. Since z has zero sum and is integral, ||z||²≥||z||_1≥2(n+1), a contradiction. The same argument with signs reversed excludes z_x≤−2.

Thus ternary f corresponds exactly to disjoint sets S,T of equal size r, with |line∩S|−|line∩T| in {-1,0,1} on every line; the squared norm is 2rn. Necessarily 2r≤n+1 (and ≤n−1 for odd n by zero sum in each direction block and its even ternary support). In particular every monochromatic pair has an opposite-sign point on its line.

## No arc can give a noncollinear short word
If S is an arc (no three collinear), its r(r−1)/2 distinct pair lines require coverage by T. Each y∈T covers at most floor(r/2), because distinct lines through y have disjoint S intersections. If r=2k≥4, any y covering k pair lines covers all S points. Every other z∈T is on one of those k lines, since yz needs an S point. This contributes at least r−1 repeat incidences above the required r(r−1)/2, whereas the available slack is only k. If no y covers k, there are too few incidences. This rules out even r≥4.

If r=2k+1≥3, equality of capacities forces each y to cover k pair lines, with no duplicate coverage. Every other T point lies on a line through y and some S point, and cannot lie on the k pair lines since that would repeat coverage. Hence all of T lies on the line through y and the sole remaining S point. Everything on this line is then exactly one S point (it is the leftover singleton at y) and r T points, violating discrepancy at most one. Therefore neither colour can be an arc for r≥3.

## Classification for r≤5
If S is collinear with r≥2 it requires at least r−1 points of T on its line L. If T has one off L and at least one on L, a joining line contains no S point, impossible. Thus S and T are on L. For r=1 their supporting points are on a unique line automatically.

If S is noncollinear and L carries a≥3 of its points, a point A∈S off L has a distinct joining lines to those points, and each needs one T point off L (its intersection with L is already positive). Along L at least a−1 T points are required. Hence r≥2a−1. This excludes r≤4 after the arc argument. For r=5 it leaves just a=3 with exactly two T points on L and three off, and exactly two S points A,B off L. Each off-line T point must be on a spoke from A to an S point on L, and also one from B. If AB meets L in an S point, the line AB has three S and needs two T, but at most one of the three off-line T points can lie on that spoke; contradiction. Otherwise no off-line T point lies on AB, and AB needs one T point, say T0 on L (impossible already if AB is parallel to L). The line joining T0 to any off-line T point has no S point: it contains neither A nor B because their lines to T0 are AB, and it meets L only in T0. Contradiction.

Conversely, any disjoint equal-size signs on one line satisfy discrepancy at most one (all other lines meet the support in at most one point). Thus for r=1,...,5 the exact number of ternary vectors in Lambda of squared norm 2rn is n(n+1) times binom(n,2r) times binom(2r,r), with zero when 2r>n. This describes the Boolean portion of low lattice shells, not the entire higher shells. It is a field-free restriction; it does not distinguish prime-power orders yet.

## Check and next gap
verify_boolean_shells.py searches normalized noncollinear S in small Desarguesian test planes. The normalization uses only affine changes of coordinates within the test plane, not an assumption in the proof. Future work: find the first noncollinear ternary shell, or prove a structural restriction at larger r; compare with two-colour secant/blocking results in finite geometry. An upper bound on these shell counts alone cannot furnish a prime-power implication without a conflicting lower bound in multi-prime order.
