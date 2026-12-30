# Scalar 5c two-shore core reconstructed

30 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and rank-four discrepancy of proper signed core F4:01346 (5c), the common scalar-quadratic-pencil branch reconstructs, with arbitrary graph order and unchanged exterior. The nonscalar branch remains open. Written self-audit, no independent review/formal verification or priority claim.

## 1. Geometry and parity

In the [F4 coordinate table](RANK-FOUR-F4-F5-PENCILS.md) the five retained types are pure g,k,h, mixed h+g, and pure f. Put r=h-g, L=span(f,k), R=span(r,g); these are disjoint-support orthogonal shores of the invisible space K. Then D=A'-A=f odot r+k odot g, and its cross block is invertible. Each column annihilates the all-ones vector. Let H,G,M be the positive sizes of the h,g,h+g types. Here r has values (+1,-1,0) and g has values (0,1,1) on the respective signed types, up to the sign of each individual vertex.

Write F=(A+A')/2. Ff is in K and vanishes at the h and g types, because every corresponding f-edge changes and the signed f-sum is zero. The two evaluations are independent on R, so Ff belongs to L. Similarly Fk vanishes at g and h+g and belongs to L. Symmetry makes R invariant as well. The reflection negating either whole shore therefore conjugates the two parents. The within-shore midpoint entries are unchanged binary adjacency entries.

At a pure f omission the h,g sites all have midpoint entry 1/2. Since F preserves the shores, the sum of midpoint coefficients against g is zero; subtracting half its zero signed total leaves a signed sum of ±1/2 on the untouched h+g type. Thus M is even. At a pure k omission the same argument against h gives H even. The zero signed totals of h and g imply their pure signed sums are the same S, and the mixed signed sum is −S. Thus G is even too. In particular r and g each have support at least four.

Assume throughout the scalar branch T=E'-E=D/p for a monic quadratic p with two distinct real roots. By the [scalar-pencil lemma](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) the invisible restrictions have those two eigenvalues, each doubled. Every active omitted projection sees both invisible roots, since an invisible eigenspace projects injectively into each shore by invertibility of the cross block, and hence each doubled eigenspace projects onto both entire shores. The [apex bound](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md) then makes the invisible eigenspaces of the old card at most one-dimensional. For any orthogonal conjugator q fixing the omitted site and the walk space, factor the actual card permutation U=qB. The commuting orthogonal residual B is symmetric. Consequently rank(U-U^T)≤2 rank(q-I), and equality forces range(q-I) to lie in the skew range of U.

For use below, the exact [paired-point identity](RANK-FOUR-F4-MIXED-SINGLETON-DECOUPLED-CLOSURE.md) implies, at any matched omission, that summing the second-coordinate change over any actual permutation cycle gives zero. If the resolvent row changes by a common scalar rational multiplier times a fixed signed vector w, the signed restriction of w to each actual cycle belongs to K, by Laurent expansion against the full ones-response. This does not assume distinct responses and does not discard unchanged sites on a cycle.

## 2. Tiny and large leaves

Both f,k are balanced signed vectors of positive even support. If both have size two, the reflection negating L is the product of their two literal transpositions, so the parents are isomorphic.

If one leaf y has size two and the other x exceeds two, literally transpose y in A'. Call the resulting parent A''. As in the [scalar leaf realignment](RANK-FOUR-F4-LEAF-SCALAR-REDUCTION.md), A''=Q_x A Q_x and D''=x odot w, where w=l+epsilon y, l=r or g according to the large leaf, and epsilon in {-1,0,1}. This follows by reversing the pure y switch; the additional x-y coefficient is integral and bounded in absolute value by one. The scalar quadratic gives E''-E=D''/p. The two-plane span(x,w) is invariant for A because Ax lies in that plane with nonzero w component and p(A)x=0. Reflecting w alone also conjugates A to A''. Matched omissions on x and R are preserved by the literal transposition; no matching at y is assumed.

At a preserved omission on x, the rank-one reflector Q_w fixes the omitted site and gives skew rank at most two. Every actual cycle meeting supp l must contain all of supp l: the R component of its signed restriction of w is a restriction of l, vanishes on the third R type, and is therefore proportional to l; it cannot be a nonempty proper restriction. As |supp l|≥4, the actual cycle has exactly four sites, all on supp l. The rank-two saturation puts w in its skew range, so epsilon=0. This makes the within-L coupling vanish, since reflecting x negates exactly that coupling and no x-y discrepancy remains after the realignment. But on K the scalar identity is

    F²-s F+D²/4 = constant times I,

where s is the sum of the two roots. The off-diagonal L entry of D² is nonzero, since r dot g=-G. A diagonal F|L cannot satisfy this identity. Contradiction. This handles all unequal tiny-leaf cases, even with arbitrarily large x.

If both leaves have at least four sites, take a g-type omission and q=Q_L. The changed row has signed direction -f+k. Every actual cycle meeting either leaf contains all of that leaf, by the signed-restriction rule and the disjoint supports of the two leaf columns. If both were in one cycle it would have length at least eight and skew rank at least six; this is impossible under skew rank≤4. The two separate cycles each contribute at least two, so both supports have exactly four sites and both cycles have length exactly four, with no other non-involutory cycle. In particular saturation puts f,k in the respective skew planes, so signs are opposite at opposite cycle positions.

## 3. The R types must all have size two

At a pure f omission the changed row is proportional to r, and q=Q_R fixes the omission. Any actual cycle meeting supp r contains all of that support: the restriction lies in R, vanishes on the mixed type, and must be a multiple of r. Skew rank≤4, so its even support H+G is at most six. If H+G=6, the cycle is exactly six sites (a seven-cycle already has skew rank six), with no other non-involutory cycle. Its skew range is supported only on supp r. Saturation at rank four puts the whole R in that range, although g is nonzero on the nonempty mixed type outside supp r. Contradiction. Therefore H+G=4. At a pure k omission the identical argument uses g, whose zero type is h, and whose support is G+M. It gives G+M=4. Positive even sizes force H=G=M=2. This uses all actual cycles, including cycles involving repeated responses, rather than a uniqueness assumption.

## 4. Six-site R row obstruction

The g-omission two four-cycles from section 2 preserve both leaf induced graphs (the parents coincide on L's support). Each symmetric circulant four-cycle adjacency acts on its skew plane by the negative of the opposite matching flag. Hence the two diagonal coefficients p_f,p_k of F|L belong to {0,-1}. The f,k norms both have square four, so its matrix in that basis is

    [ p_f  x ]
    [ x  p_k ],

with x an integer in [-2,2] by the signed balanced row sums across the other leaf. Since H=G=M=2, the Gram matrix of r,g is [4,-2;-2,4], and D²|L is four times this matrix. Commuting F with D² (from the scalar identity) gives p_f=p_k=p_0. The scalar identity's off-diagonal L equation now gives

    x(2p_0-s)=2.

In particular x≠0. Anticommutation (F-sI/2)D + D(F-sI/2)=0 follows by subtracting the quadratic identities of A and A'. Because D f=4r, D k=4g it yields

    F r=(p_0-2/x) r-x g,
    F g=-x r+(p_0-2/x)g.

All graph entries on R support are unchanged binary. Negate all four signed columns simultaneously if necessary to arrange S≥0, where each pure R type has signed sum S and the mixed type has sum −S. Thus S=0 or 2. Choose a positive h site (one exists in either case), and call a,b,c its signed neighbor sums in h,g,mixed types respectively. Since h has two sites and the selected site is positive, the necessary row constraints are

    a-b=p_0-2/x,       b+c=-x.

If S=0, a in {-1,0} and b,c in {-1,0,1}. If x=1, the first equality forces a=-1,b=1,p_0=0, hence c=-2. If x=2, the second forces b=c=-1, and a-b≥0>p_0-1. If x=-1, the first forces a=0,b=-1,p_0=-1, hence c=2. If x=-2, the second forces b=c=1, and a-b≤-1<p_0+1. Each is impossible.

If S=2, a in {0,1}, b in {0,1,2}, c in {-2,-1,0}. For x=1 the first requires b≥2 and the second c≤-3. For x=2 it requires b≥1 and c≤-3. For x=-1 the first requires a≥1+b, so b=0 and c=1. For x=-2 the second requires b=2,c=0, whereas the first gives a≥b. Again every case contradicts its binary signed-sum bounds. This is an exact eight-way row argument, not an enumeration of graph orders.

All scalar 5c possibilities are therefore reconstructed (literal tiny-tiny is the only surviving alignment form).

## 5. Audit and limits

The parity argument uses midpoint binary entries only on unchanged types; the changed half-entries are explicitly subtracted. Orthogonal shore reflections are not assumed to be permutation isomorphisms; the tiny transposition is literal, and actual matched permutations at preserved omitted labels provide the skew bounds. The cycle restriction is valid even for repeated full responses. Saturation uses exact rank four and excludes an entire surviving third type, not just a numerical support estimate. The final six-site row obstruction uses the correct scalar identity, not a claim that D² is scalar; the proved commutation and anticommutation have different roles. Arbitrarily large unchanged exterior does not affect these signed row equations because all four invisible columns vanish there.

Underlying signed classification [Stanić, Theorem 4.3, Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272), with earlier [ProofAtlas low-corank route](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited (retained proof not accessible). Renewed direct source search December 30 again found [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), a proposed distinct-full-walk theorem whose full manuscript is still inaccessible here. Distinct-response cases may overlap; tiny leaf repeated responses are outside its advertised hypothesis. No validity or priority conclusion. Scope here is an unfinished branch of corank four: nonscalar 5c, other small cores, rank-two discrepancies and the unrestricted conjecture remain open. Keep on research.
