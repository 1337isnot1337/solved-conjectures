# Entire unbalanced signed four-cycle excluded: two mixed shores

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last size profile of the unbalanced four-type signed cycle, with both shores of types (2,4), is impossible. With the earlier all-four and mixed-versus-eight exclusions, this completes the unbalanced signed cycle at full walk corank four and aligned rank-four discrepancy, uniformly over graph order and exterior. The four-type path, disconnected rectangles and rank-two discrepancy at corank four remain. No general conjecture resolution, priority, independent review or formal verification.

## 1. Setup and a rank-one realignment for every opposite omission

Use [the shore bound](RANK-FOUR-UNBALANCED-C4-SHORE-BOUND.md), [all-four closure](RANK-FOUR-UNBALANCED-C4-ALLFOUR-CLOSURE.md) and [mixed-eight closure](RANK-FOUR-UNBALANCED-C4-MIXED-EIGHT-CLOSURE.md). Write the shores as L=span(y,x), R=span(z,w) of two disjoint balanced signed type lines each; y,z have size two, x,w size four. After signs are absorbed into the indicator columns,

    D=y odot (z+w)+x odot (z-w).

The common invisible space is K=L orthogonal direct sum R. The midpoint F preserves each shore because every cross block changes and has midpoint 1/2. The cross block on K of A is invertible. So every invisible eigenspace projects injectively onto either shore, has dimension at most two, and every doubled root is visible at every active omission. Every active input sees at least two distinct roots. Denote the count of unseen simple invisible roots by b(v)<=2 as before.

At any omission v in L, literally transpose the two z sites in the new graph, leaving A unchanged. This gives the realigned partner Q_w A Q_w, and preserves the actual card match at v. The new resolvent row changes only on the w support, and there it is a nonzero rational scalar times w (a rank-one reflection, with nonzero leading cross entry because the original D cross block is full). The signed-cycle restriction thus forces all four w sites into one actual cycle. All have globally unique full response: a two-coordinate difference in K cannot be supported on a four-site disjoint type. The same construction at R omissions literally transposes y instead, giving Q_x A Q_x, with all four x sites in a single changed compressed cycle.

The diagonal and full response functions are matched for the realigned partners as well. They are unchanged for all large sites, and unchanged on the switched tiny pair because the large-line reflection fixes those coordinate vectors and ones. These realignments are only used for omissions fixed by the tiny transposition. We make no assumption about the matching at the transposed pair.

## 2. Every low opposite omission has an exact four-cycle on the large target

Fix an omission v in L with b(v)<=1, use the realigned pair Q_w A Q_w, and let P be an actual card permutation and B=Q_w P its commuting orthogonal residual on the old card. The rank-one skew expansion gives

    rank(skew B)<=2 b(v),
    rank(skew P)<=2+2 b(v)<=4.

The unique cycle containing all four changed w sites has skew rank at least two. At rank two it is exactly those four sites. B acts involutorily off w; if its skew were nonzero, it would contain the original unseen eigenvector at the one rotating unseen simple root, whose L projection is nonzero. That would contradict its skew being supported only on w. Thus B symmetric, and rank-two saturation puts w in the quarter-turn plane on those four sites.

Consider rank four. Then b(v)=1, residual skew rank two, and both w and the residual skew range lie in N=range(skew P). In particular the original unseen eigenvector phi belongs to N. Its L projection is nonzero and vanishes on the omitted type, hence is supported on the whole other L type, either two or four sites. Its R projection is nonzero by cross-block invertibility. We check all possibilities:

* If the other L type has four sites, w and that type occupy eight long-cycle sites, the maximum at rank four. Any nonzero z component of phi would add two further sites, impossible. Hence phi has nonzero w component, the cycles are two exact four-cycles, one on w. Since w lies in that quarter-turn plane, Q_w times its rotation is symmetric on w; B skew is supported off w, contradicting phi's w component.
* If the other L type has two sites and phi has nonzero z component, then w, that source pair, and z occupy eight sites. Exactly two four-cycles occur, one exactly w. Again Q_w P is symmetric on the w block because w lies in its quarter-turn plane. (If phi also has w component the residual support again gives a contradiction, but this is not needed.)
* If the other L type has two sites and phi has zero z component, then its w component is nonzero. The cycle containing w has length four, five or six. If it has length four, B is symmetric on that block, so the residual skew cannot contain phi with its nonzero w component. If length five, it is the single non-involutory cycle at rank four and cannot contain all six required w plus other-source sites. Length six is the sole long cycle and contains exactly the four w and two other-source sites. Both w and the other-source signed line belong to N: the latter follows by subtracting phi's w projection. On a six-cycle every vector of N sums to zero on each parity class. The two opposite signs of the other-source pair must lie on the same parity; that parity has exactly one remaining w site and cannot balance w. Contradiction.

We have proved the needed, deliberately local statement in all cases: at every low omission the four large target sites form an actual four-cycle, with the signed target w lying in its two-dimensional skew plane. Other non-involutory cycles are permitted in the surviving rank-four second case. No global residual symmetry is assumed there.

The four target full degrees are signed-balanced at every degree level (the ordinary local degree histogram of the realigned switch), so either all four have one degree or there are two levels each with one plus and one minus. In a single band a card matching must alternate signs around its actual cycle, giving equal signs at opposite positions, contrary to w in the skew plane. The two levels must differ by one, because the incident edge change gives a transition of at most one and a four-cycle must visit both. Thus label them L+,L-,H+,H-, H=L+1. After normalizing by the actual omitted signed row sign, the unique possible matching on the four target sites is

    L- -> L+ -> H+ -> H- -> L-.

To verify, for positive omitted sign the old local degrees in that order of labels L+,L-,H+,H- are L,L-1,L+1,L, and the new degrees L-1,L,L,L+1. The two forced transitions are L- to L+ and H+ to H-; the other two must join them into one four-cycle, and negative omitted sign reverses it. In particular whenever all four omissions of a large source type are low they have one common normalized cycle on the opposite large target.

## 3. One of the two large source types must be low

Suppose both x and w have two unseen simple roots. Then the full invisible spectrum consists of four distinct simple roots. Each of the two pure coordinate directions x,w sees exactly two, and lies in its own two-dimensional cyclic invariant plane. Since x and w have disjoint supports, their inner product is zero. If the two visible root sets meet in exactly one root, its two nonzero spectral projections are on the same simple eigenline, giving a nonzero inner product, contradiction. If their sets are disjoint the cyclic planes are orthogonal, and in particular <Ax,w>=0, contrary to the nonzero cross block between those two types. If the sets coincide both vectors lie in one common two-root invariant plane, which they span by their independence. But Ax has a nonzero component on the tiny opposite type z (the cross D row from x meets z), so cannot belong to span(x,w). All possibilities are impossible.

Thus at least one of the two large types is low. The b count is constant within a signed type (their K projections are nonzero multiples of the same direction). Exchange shores if necessary so all four x omissions are low. Section 2 supplies one common normalized four-cycle on w for those omissions. For each reverse omission on w (even if high), realign the tiny y. Only x sites change. Compress any actual cycle of its matching through unchanged old/new card points. A compressed one-cycle is impossible because the site's pair of points changes, and a two-cycle is impossible because distinct full response slopes give distinct lines with a unique intersection. Signed cycle balance requires even length (the scalar row direction is x). Thus all four changed sites form a single compressed four-cycle, possibly with unchanged intervening actual sites. This gives exactly the reverse four-cycle needed for reciprocity, even without skew equality in that direction.

## 4. Broader two-direction four-site reciprocity

We spell out why the [ordinary corank-two four-site reciprocity](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md), section 4, applies despite the two different tiny realignments and the four-dimensional K. Denote the matched full response functions lambda_i and diagonal resolvents a_i. All four sites separately on X=supp x and Y=supp w have distinct lambda. Write E,E' for the original full resolvents, and T=E'-E. On cross entries of X,Y, the signed type geometry of K and symmetry give

    T_vi=kappa x_v w_i   (v in X, i in Y),

with common rational kappa nonzero from its leading adjacency coefficient. Both literal tiny transpositions fix X and Y pointwise. Hence this same cross entry, same a and lambda, and same symmetric average F_res=(E+E')/2 are used in the forward and reverse paired line computations. At an x omission the realigned change is only on Y, and at a w omission only on X. No global identity of the two realigned adjacencies is asserted.

For a fixed omitted v, put theta_v=a_v/lambda_v² and D_ij=(a_i-a_j)/(lambda_i-lambda_j) on the changed four-site support. As in the paired point derivation in the cited corank-two proof, the intersection of the two site lines has abscissa

    a_v r_ij=lambda_v/2 [theta_v(lambda_i+lambda_j)-D_ij].

The actual or compressed four-cycle relates the two points of each site to intersections with predecessor and successor. Normalizing its direction by omitted sign and subtracting those intersections gives

    theta_v L_rho - M_rho=2 kappa w/lambda_v,
    L_i=lambda_rho(i)-lambda_rho^(-1)(i),
    M_i=D_(i,rho(i))-D_(i,rho^(-1)(i)).

The normalized forward cycle rho on Y is common for all v in X (section 2); two distinct lambda_v give distinct theta_v by the equation and kappa!=0. Subtracting two equations yields L=k w, M=d w with k!=0. Put C=d/k. Adjusted secant slopes D_ij-C(lambda_i+lambda_j) are constant on the cycle edges. Integrating yields

    a_i=A_Y+B_Y lambda_i+C lambda_i²   (i in Y),
    a_v=B_X lambda_v+C lambda_v²       (v in X),
    B_X=2kappa/k !=0.

Now fix any reverse omission i in Y, whose normalized compressed four-cycle sigma on X was obtained in section 3. The reverse equation is (theta_i-C)L_sigma=2kappa x/lambda_i. Hence D_i=lambda_i(theta_i-C)!=0 and opposite sites of sigma have opposite x signs (the successor-minus-predecessor difference negates at opposite sites). The cycle-wise signed sum also gives sum_(v in X) x_v lambda_v=0, by summing the changed paired second coordinates around the cycle; this is valid after compression because other points are individually unchanged.

Set N_Y(i)=lambda_rho(i)+lambda_rho^(-1)(i), N_X(v)=lambda_sigma(v)+lambda_sigma^(-1)(v). Averaging the two intersection abscissae in each direction gives the same cross average resolvent entry,
    
    F_res(vi)=C lambda_v lambda_i+B_Y lambda_v/2+B_X(2lambda_i-N_Y(i))/4,
    F_res(iv)=C lambda_i lambda_v+B_X lambda_i/2+D_i(2lambda_v-N_X(v))/4.

Their equality implies

    D_i N_X(v)=2(D_i-B_Y)lambda_v+B_X N_Y(i).

Opposite cycle sites v,h have identical N_X and distinct lambda values. Thus D_i=B_Y, nonzero. N_X is consequently constant, so the opposite-pair lambda sums on the reverse four-cycle coincide. The separate signed-sum identity with opposite sites of opposite signs imposes an adjacent-pair sum equality as well. As in the cited proof, these two equations force two of the distinct lambda values to coincide. Contradiction.

This excludes the final (2,4) versus (2,4) profile without any additional finite coefficient enumeration. In fact the reciprocity only requires one direction's common normalized four-cycle, not low visibility in both directions.

## 5. Audit, attribution and boundary

All realignments are literal disjoint tiny transpositions and match only fixed omissions. The low-case skew rank-four saturation includes w and the original unseen simple eigenvector, which is why the support count and parity argument use those vectors. When a rank-four motion survives we assert merely the needed local quarter-turn on the large target; we do not claim the whole residual is symmetric. The high-high exclusion uses the pair of simple-root visible sets of the two orthogonal input lines and the full cross block, not a scalar-pencil assumption. Compression of the reverse cycle uses the scalar row after a rank-one realignment, so repeated responses on tiny pairs and unchanged exterior are irrelevant. The two average-resolvent entries used by the reciprocity are identical to the original aligned parents' cross entries because both literal realignments fix the two large sites under consideration. All divisions are the nonzero rational ones justified in the four-cycle equations.

The signed type is classified by [Stanić](https://doi.org/10.26493/1855-3974.3666.43a); the reciprocal paired-point route uses the campaign's earlier ordinary corank-two closure and credits [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (underlying retained proof unavailable), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), and [Rutz](https://aixiv.online/abs/2612.12018) (proposed distinct-response result; abstract accessible, full proof inaccessible). The present two tiny types have repeated full responses, outside that advertised distinct-response scope. No exact earlier closure found in the bounded primary-source search; no priority guarantee. This is self-audited only and remains on research, not a general Kelly–Ulam proof.
