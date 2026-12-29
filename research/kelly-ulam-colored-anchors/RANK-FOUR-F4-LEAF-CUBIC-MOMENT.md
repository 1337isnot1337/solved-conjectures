# A cubic diagonal-moment obstruction for isolated-leaf F4 cores

29 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At walk corank four and rank-four aligned discrepancy, exclude the previously open six-type F4 core 6b and the previously open five-type F4 cores 5a, 5d, 5e. This single argument also shortens the existing 7a/6a/6c/6d exclusions. It reduces 6e and 5f to an explicit two-shore reflection, with bounded active support but arbitrary graph order and exterior. The latter two cores remain open. Self-audited, no independent review, formal verification or priority claim.

## 1. Midpoint block structure

Use the signed projective coordinate lists of the [F4 pencil file](RANK-FOUR-F4-F5-PENCILS.md) and [proper-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md). Let A,A' be aligned ordinary-deck mates, with common walk-invisible space K of dimension four, D=A'-A of rank four and F=(A+A')/2. The restrictions of A,A' agree on K-perpendicular and both preserve K. Their full diagonal resolvent functions are equal, hence

    diag(A'^j-A^j)=0 for every nonnegative integer j.

For the result here, only j=3 is needed after the walk-space alignment.

Take f,h,k,g as the four independent signed columns from the F4 row list

    g,k,h-k,h,h+g,h+k,f,f+k.

Then D=f odot h-f odot g+k odot g, where odot is the symmetric dyad. Assume the last f+k type is absent and the f type nonempty. In particular f is a signed column supported on its own type and is perpendicular to h,k,g. The k and g supports are disjoint. Put l=h-g, so D=f odot l+k odot g. Denote the pure f,g types by their row labels.

At every retained row type with l nonzero, every entry of D from that site to a member of supp f is ±1, and therefore the corresponding entry of the midpoint F is 1/2. Since f annihilates ones, Ff vanishes at all such row evaluations. Likewise at every site of supp k, Fg vanishes: k and g supports disjoint, f zero there and on supp g, so every D entry from that k site to a g site is ±1 and the midpoint sum against g is zero. Both Ff and Fg belong to K.

Suppose first the pure g type is present, the evaluations with l nonzero span the h,k,g coordinate space, and the evaluations on supp k span the h,k coordinate space. It follows that Ff is a multiple of f and Fg belongs to span(f,g). Symmetry of F and perpendicularity f,g then force Fg also a multiple of g. In particular L=span(f,g) and its perpendicular complement R in K are each invariant for F. Write

    c=(h^T g)/||g||²,   h_0=h-c g.

Then R=span(h_0,k), and the exact block expression for D on L+R is

    D=(c-1) f odot g + f odot h_0+k odot g.

Here c<1: the only row type in both h and g is h+g, with equal signed entries, while the nonempty pure g type contributes to the denominator and not the numerator. In particular c is the fraction of g sites in h+g, possibly zero. The first dyad is the L-by-L block of D and the other two dyads are the cross block. The R-by-R block is zero. All assertions include the actual signs at every vertex and arbitrary repeated vertices within each type.

## 2. The cubic obstruction

Compute the full cubic difference exactly from A'=F+D/2, A=F-D/2:

    A'^3-A^3=F²D+FDF+DF²+D³/4.

Within K, F preserves the two perpendicular blocks and D_RR=0, so the first three terms have zero R-by-R block. The only possible three-step route from R back to R in D³ is R→L→L→R, as D_RR vanishes. Direct multiplication, using f perpendicular g and both perpendicular R, gives

    (D³)_RR=(c-1)||f||²||g||² (h_0 odot k).

Now take any retained mixed h+k or h-k site i. Its f and g evaluations are zero, so P_K e_i lies in R. Since both parents agree on K-perpendicular, their cubic difference is supported on K, and its diagonal entry at i is exactly

    (A'^3-A^3)_ii
        = (c-1)||f||²||g||² (h_0)_i k_i / 2.

At this mixed site (h_0)_i=h_i and h_i k_i=+1 or -1, according to its type (the row switching sign squares to one). All factors are nonzero. This contradicts equality of the aligned diagonal cubic moments. No pencil root classification, card permutation skew argument, or simple spectrum is required.

## 3. Verify each template

The exact zero-based retained row index lists (using the F4 list in section 1) for the newly excluded templates are

    6b: 012356 = g,k,h-k,h,h+k,f;
    5a: 01236  = g,k,h-k,h,f;
    5d: 01256  = g,k,h-k,h+k,f;
    5e: 02456  = g,h-k,h+g,h+k,f.

All have a nonempty pure g and f type. For 6b and 5a the l-nonzero evaluations include g,h-k,h, an independent triple on h,k,g. For 5d and 5e the l-nonzero evaluations include g,h-k,h+k, likewise independent. The k-support evaluations include pure k and h-k in 6b,5a,5d, and the two h±k in 5e; either pair spans h,k. All have at least one h±k mixed site to which section 2 applies. Hence these four previously open classes are impossible.

The same hypotheses hold for 7a=0123456 and 6a=012346, 6c=012456, 6d=023456. The argument is thus a short common proof of their earlier exclusions. We do not alter the earlier proof packages: the new contradiction is independent of their scalar/nonscalar pencil analyses.

## 4. When the pure g type is absent

The same midpoint mechanism gives a concrete remaining structure in

    6e: 123456 = k,h-k,h,h+g,h+k,f;
    5f: 12456  = k,h-k,h+g,h+k,f.

These contain f and h+g, not pure g or f+k. Now c=1, so l=h-g is perpendicular to g. The four columns f,g,l,k span K, with f,g perpendicular to each other and to l,k. The l and k supports may overlap. The evaluations with l nonzero include the two h±k, spanning h,k; the k support also includes both mixed types. Consequently both Ff and Fg belong to L=span(f,g), by the same midpoint vanishing tests (we do not assert either is a scalar eigenvector). Symmetry makes R=span(l,k)=K intersect L-perpendicular invariant too. The exact D=f odot l+k odot g has only off-diagonal blocks for this splitting. The reflection Q negating L and fixing R and K-perpendicular therefore preserves F and reverses D, so A'=Q A Q. The full resolvent difference also has only cross blocks. This alone is not graph isomorphism. If both f,g are two-site supports, however, their balance gives two literal disjoint transpositions, whose product is Q, and hence reconstruction.

There is a useful uniform card-motion bound in either template. The cross block of A|_K from either shore to the other is nonzero and invertible: F has no cross block, D crosses via the independent bases f,g and l,k. Any eigenvector of A|_K with zero component on one shore is then zero, so the projection of each full invisible eigenspace onto either two-dimensional shore is injective. Its dimension is at most two; a doubled eigenspace projects onto both whole shores. All active omitted sites have P_K e_v in exactly one of the two shores and nonzero. A doubled invisible eigenspace thus has nonzero projection of P_K e_v, and at least two distinct invisible eigenvalues have nonzero projections: otherwise P_K e_v would itself be an eigenvector supported in one shore, impossible by the invertible cross block. At most two simple invisible eigenvalues can vanish at v.

Negating the shore opposite to the omitted site is a rank-two orthogonal conjugator fixing e_v (negating either shore reverses D). For any actual matched card permutation U, write U=Q_v B on survivors, with B orthogonal, commuting with the old card and fixing its all-ones walk space. The invisible card eigenspace dimension at a full invisible eigenvalue drops by one when the omitted evaluation is nonzero; at a zero evaluation it increases by at most one. At other eigenvalues it is at most one. This is the apex zero-extension argument used in the [active-core bound](RANK-FOUR-F5-ACTIVE-CORE-BOUND.md). Hence only the at most two zero-evaluation simple full invisible eigenvalues can contribute to the skew part of B, each in at most two dimensions. Thus

    rank(B-B^T)<=4,
    rank(U-U^T)<=2 rank(Q_v-I)+rank(B-B^T)<=8.

The second inequality follows by expanding U-U^T=(Q_v-I)B-B^T(Q_v-I)+(B-B^T). Four nonreal permutation eigenvalue pairs can cover at most sixteen vertices in non-involutory cycles, since each length-ell cycle contributes floor((ell-1)/2) pairs.

For either template, full response repeats are characterized by e_i-e_j in K. Because its shores have disjoint site supports, a repeated pair on L can occur only within a signed f or g support of size two. In 6e there is no repeated pair on R: both pure l,k types occur, as do both l±k mixed types (the h+g site is the pure g coordinate in the new basis). Any nonzero linear combination of l,k is nonzero on at least three row types. In 5f the pure l type is absent but pure k and both l±k occur. A combination with nonzero k coefficient can have support of two sites only by vanishing on one mixed type; the magnitude on the other mixed type is then twice the magnitude on pure k. It cannot be e_i-e_j. A multiple of l can give a repeated pair only when its support consists of two oppositely signed sites. No repeated pair includes exterior sites or crosses the shores, since any nonzero component on a shore has signed sum zero and therefore at least two nonzero coordinates on that shore.

At any mixed l±k omission v, both f and g supports are changed (already by the nonzero leading coefficient of the resolvent difference row in D). Every changed site with a full response not repeated at any other changed site must belong to an actual non-involutory cycle of U: compress through unchanged points, whereby a one-cycle is impossible and a two-cycle with distinct slopes would require two distinct intersections of the same two lines. Thus if both f,g supports have sizes at least four, their combined size is at most sixteen. If one has size two, the other when of size at least four has size at most sixteen. The case both two is already reconstructed. In 6e, at a pure f omission all l sites change, and at a pure g omission all k sites change. All these right-shore responses are distinct, so each of supp l and supp k has size at most sixteen. In 5f, at a pure g omission supp k includes the entire R shore; at most two sites could have repeated full responses by the preceding calculation, so this right shore has at most eighteen sites. Here these are necessary structural support bounds, not an enumeration of graph orders and not closure of either reflection case.

## 5. Audit and sources

The underlying Stanić templates come from [the accepted signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3, Figure 1. The ledger groups its projective blowups up to switching and exchanging parents; switching is absorbed into the signed column coordinates, not performed on the simple adjacency. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records earlier low-corank spectral and finite-core work, with retained full argument inaccessible. Renewed primary-source checking Dec 29 included [Dufresne et al. 2604.16567](https://arxiv.org/abs/2604.16567), [Oliveira–Thatte 1301.4121](https://arxiv.org/abs/1301.4121) and [the polynomial-complement deck theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r12); no accepted general resolution or exact cubic-moment exclusion located in the bounded review. Credit the prior deck-spectral alignment, not novelty of the classification or the general approach.

Audit: Ff and Fg vanish at the stated types by the midpoint 1/2 condition and balance of the signed columns, not by properties of F alone. In the pure-g-present cases h,g need not be orthogonal; h_0 subtracts their true Gram projection before the R-by-R multiplication. Equality of every aligned resolvent diagonal gives equality of cubic moments; the full cubic difference is supported on K, so no exterior coordinate assumption enters. The c=1 case instead establishes reflection without claiming individual f,g midpoint eigenvectors. Its card-motion bound uses only invisible eigenspaces, correct treatment of doubled eigenspaces and the invertible off-diagonal block; no full spectrum simplicity is assumed. The site bounds only count changed sites of unique response on actual non-involutory cycles and allow repeated pairs. The six/five-type exclusions stated in section 3 are complete under the fixed corank-four/rank-four scope, 6e and 5f are not. General Kelly–Ulam remains open. Keep on research pending independent mathematical review.
