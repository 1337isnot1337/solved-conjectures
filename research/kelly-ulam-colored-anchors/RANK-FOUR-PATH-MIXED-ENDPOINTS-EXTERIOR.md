# Mixed endpoint path: all six neutral partner occurrences lie outside the signed core

31 December 2026. Restricted necessary-structure result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the zero endpoint cross-response branch of the connected four-type path with two mixed shores, the two three-site neutral partner sets each lie entirely outside all four signed types. They may still overlap each other. The unchanged adjacency block between the large endpoints is a two-by-two binary matrix blown up on their opposite cycle pairs. The remaining arbitrary exterior extension is open. No general resolution or independent review.

## 1. Local data, including the degree constraints

Use [the mixed-endpoint reduction](RANK-FOUR-PATH-MIXED-ENDPOINTS.md). The signed path is x–z–y–w; x,w have four sites each, y,z have two. The split pencils give b=2 eps, f=-2 eps with eps in {+1,-1}; a=e in {0,-1}. Denote by edge=-a the common internal edge flag of the two tiny pairs. The within-tiny adjacency is the complete matching between opposite signs on y and z. For a w site of sign r, its edges to a y or z site of sign s are respectively given by sr=-1 and sr=-eps. These follow from the exact binary signed-column sums in the previous proof, not just from a generic quotient adjacency assumption.

At each z omission literally transpose y in the new parent. Its remaining reflection is on x. The actual permutation is a four-cycle on x, with all other cycles involutory. The x cycles for the two z omissions have inverse orientations by the incident degree-normalization lemma. All four x sites are in two adjacent full-degree bands, one plus and one minus sign in each. Write R for the rotation at z+, and p=R x. Then p is up to sign the vector of the full-degree bands on x: in the normalized order L-, L+, H+, H-, the x signs are (-,+,+,-), so one of the two rotations yields (-,-,+,+), and the inverse yields its negative.

As previously shown, S_x consists of exactly three sites outside x,y,z whose x-column is (1±p)/2. Label them 0,1,2 with the p-column signs (+,+,-), using the actual rotation at z+ to define p. Indeed the three surviving active x columns at z+ have signed flags eps,-eps,+1, so the positive sign occurs twice. At z- the inverse rotation changes the sign assignment. Their active sets are

    T_+ = (y+,y-,z-),   T_- = (y+,y-,z+).

Each matching sends T to S_x and S_x back to T because all cycles outside x are involutory. The outside-to-outside adjacency is unchanged by reflection on x alone. Consequently each bijection m from T to S_x imposes

    A_(u,v)=A_(m(u),m(v)),
    A_(u,m(v))=A_(v,m(u))     (u,v in T).
    
In addition, if z_s is the omitted site and d(.) denotes the full degree,

    d(m(u)) = d(u) - A_(u,z_s) + A_(m(u),z_s).

This last relation accounts for the deleted edge on both sides; equal card degrees alone are not equal full degrees.

We know that S_x contains either zero or two w sites. If it contains two, mark its three sites by r_j=0 for exterior or r_j=±1 for a w site with that sign. The condition w^T A p=0 gives sum r_j p_j=0, where p_j means the column sign (+,+,-). Every exterior vertex has identical adjacency on the two y sites, and identical adjacency on the two z sites: its entries of A y and A z vanish by the full K restriction. Thus the one exterior site in this branch has two independent binary adjacency bits to y and z. The internal S_x graph has three independent edge bits.

## 2. Exact finite local check

The accompanying [mixed-endpoint-neutral-partner-filter.js](mixed-endpoint-neutral-partner-filter.js) enumerates only the just-derived local signed profiles, not parent graph orders. Its loops are:

- eps and edge, each with two values;
- all three r_j in {-1,0,1}, exactly two nonzero and signed-column balance;
- four possible exterior adjacency pairs and eight possible induced S_x graphs;
- all permutations of the three sites at each omission, keeping the prescribed column signs and the two displayed adjacency identities;
- solve the three linear equalities of relative full partner degrees across the two omissions, with delta=d(z)-d(y).

The two tiny pairs each have one common full degree because their signed difference is in K. A partner degree relative to d(y) equals either 0 or delta plus the two adjacency corrections. The code solves those exact integer-coefficient equations without a finite degree range; a free delta is permitted if the equal-degree test holds identically. The code was executed directly and returned exactly eight necessary local records. They have this complete compressed table:

    eps   edge   r              exterior bits   S_x edge mask   delta
    -1    1      (s,-s,0)       1 or 2           6               -1 or +1
    +1    0      (s,-s,0)       1 or 2           1               -1 or +1

where s=±1; bits=1 (y only) gives delta=-1, and bits=2 (z only) gives delta=+1. The masks use bits for pairs 01,02,12 in that order. Each row has four records. The code lists every matching as well as these data. The crucial consequence is that in all eight records the two w partner sites have equal full degrees, opposite w signs and the same p-column sign (+).

The reverse analysis with x,w and y,z exchanged replaces eps by -eps, while leaving edge unchanged. Thus if S_x includes two w sites, its necessary flag is edge=(1-eps)/2; if S_w includes two x sites, its necessary flag is edge=(1+eps)/2. These conditions cannot hold simultaneously.

## 3. A cross-block argument excludes either intersection

Suppose S_x has two w sites. By section 2 these have the same full degree. The w four-cycle degree argument at a y omission places them in one of the two adjacent full-degree bands of w, each of size two and each signed-balanced. Thus they are exactly one whole degree band. Their adjacency columns on x coincide, both equal to (1+p)/2. Call that column c.

The other two w sites lie in the other degree band and have opposite w signs. Since A w has zero x projection and indeed vanishes at every x site (there is no x–w coefficient in the full restriction on K), signed balance implies their two x columns also coincide, say c'. This follows pointwise after the first two equal columns of opposite signs cancel. If c'=c, all four w sites would be neutral partners of x, contradicting the exact count of three. Therefore some x site has different entries of c,c'.

At that x site, the binary adjacency column on w is exactly the indicator of one whole w degree band. Such a column is (1±p_w)/2, where p_w is the rotated w sign vector from a y omission. Hence this x site belongs to S_w. Its opposite-core intersection is even by the same signed-balance argument, so S_w contains two x sites. The two necessary edge flags from section 2 are incompatible. This contradiction excludes S_x intersecting w; exchange shores to exclude S_w intersecting x. Both partner sets are entirely exterior.

Finally consider the unchanged x–w adjacency block. Each column on x is balanced against x, but none is (1±p)/2 because no w site is in S_x. Among the six balanced binary columns on four sites (zero, all-one, and the four pairs taking one of each x sign), the remaining nonconstant columns are the two opposite-cycle-pair indicators. Therefore every column is constant on each pair of opposite x sites. Applying the reverse conclusion to rows makes every row constant on each pair of opposite w sites. The block is precisely a binary two-by-two block blown up by these pairs, with sixteen necessary matrices.

## 4. Audit and limits

The count of eight uses only necessary identities for actual paired cards, including the two literal tiny-site realignments that fix their omitted vertices. The exterior bits are exhaustive for an actual exterior vertex by A-invariance of the balanced signed type indicators. The two exact four-cycles justify the opposite orientations and the same set S_x in both cards. The finite check does not bound the number of other vertices, assume their matching, or use a numerical search for equal decks. The last contradiction compares full degrees only after the explicit local-degree correction. Equal degrees locate an entire band because the earlier nonzero leading incident discrepancy and low omission proof gives exactly two adjacent bands of two. The argument allows S_x and S_w to overlap in the exterior and does not reconstruct the parent graphs.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), earlier campaign paired-card and skew estimates, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank framework (retained proof inaccessible). Renewed bounded search found [Rutz](https://aixiv.online/abs/2612.12018), proposed distinct walk-sequence theorem (abstract accessible; full text unavailable here), not covering the repeated tiny-pair responses in this profile as advertised. No priority or correctness claim for other work and no independent mathematical review of this result. Retain on research.
