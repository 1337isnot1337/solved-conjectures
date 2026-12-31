# Mixed endpoint path: the two irreducible pencils are impossible

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This closes eight of the sixteen necessary split-pencil coefficient tuples of the both-mixed nonadjacent-large signed path at walk corank four and aligned rank-four discrepancy. Specifically both complementary endpoint characteristic quadratics cannot be irreducible over Q. The other eight tuples (one reducible pencil), mixed-versus-eight paths, disconnected rectangles and rank-two discrepancy remain. Arbitrary parent graph order and exterior.

## 1. High endpoint realignment with no changed paired points

Use [the mixed endpoint reduction](RANK-FOUR-PATH-MIXED-ENDPOINTS.md) and [the exterior-only partner theorem](RANK-FOUR-PATH-MIXED-ENDPOINTS-EXTERIOR.md). The large types x,w have size four and tiny types y,z have size two. We are in the zero endpoint cross-response branch. Put h=z-eps y, g=y+eps z, eps=±1. The two orthogonal invariant cyclic planes V=span(x,h), W=span(w,g) have matrices

    [[d,-2],[-2,a+eps]], [[k,-2],[-2,a-eps]],

respectively, where a,d,k in {0,-1}; in each chosen basis the two vectors are orthogonal and have equal length two. The four invisible roots are all distinct, with each endpoint seeing only its own plane and each tiny direction seeing both. Each four-site endpoint has two adjacent full-degree bands, with one positive and one negative sign in each. Its normalized quarter-turn at an incident tiny omission has order L-, L+, H+, H- up to reversal. The exterior-only theorem says the x–w block is constant on the opposite cycle pairs of each endpoint. In particular at an omitted x site, any two w sites in opposite cycle positions have equal adjacency to that site but different full degrees, hence different card degrees.

Fix a site v in x. Literally transpose the two z sites in the new parent, preserving the matched card at v. The resulting partner is Q_w A Q_w; the other rational conjugator is Q_g, because Q_w Q_g=Q_W negates W and commutes with A. Both are rank-one reflections fixing the omitted site and the ones vector. Since the x direction is perpendicular to W, the full old/new resolvent row at v is unchanged under this realignment. The full responses and diagonal resolvent entries also agree at each site: for Q_w this follows from the disjoint signed indicator basis of K, and its identity action on the common full walk space. By the block inverse formulas the full paired card fingerprints therefore agree pointwise before applying any actual permutation. An actual survivor isomorphism P can only permute vertices with identical paired card fingerprints, including identical card degree.

Suppose the unseen W characteristic quadratic is irreducible over Q. For the rational residuals B_1=Q_w P and B_2=Q_g P, the [conjugate-root argument](RANK-FOUR-PATH-ALLFOUR-ENDPOINT-CLOSURE.md), section 2, applies. Only the two unseen simple W roots can have rotating invisible card eigenspaces, each of dimension at most two by the apex argument. Rationality and algebraic conjugacy imply the skew rank of each B_i is zero or four. Because B_2=Q_W B_1 and Q_W has determinant -1 on each possible two-dimensional unseen invisible card eigenspace, both residuals cannot rotate at a common root. Thus at least one B_i is symmetric. The rank-one skew expansion then gives rank(P-P^T)<=2.

Rank two is impossible. With a symmetric residual for Q_w, equality forces w into the skew range of P, hence the four w sites exhaust a single exact four-cycle. All these sites would have identical card degree because their paired fingerprints are unchanged, contrary to the two opposite cycle positions with equal deleted incidence but different full degrees. With a symmetric residual for Q_g, equality instead forces the four sites y,z into a single exact four-cycle. But the two y sites have different card degrees: they have equal full degree (their difference is in K) and the omitted x site is adjacent to exactly one of them since the within-shore signed coupling is eps. Again a whole unchanged-fingerprint cycle is impossible. The rank bound leaves P symmetric, i.e. an involution.

## 2. Every high endpoint omission pairs the other endpoint within its degree bands

For this P, at least one symmetric B_i implies P commutes with the corresponding line reflection. If B_1 is symmetric, P w=σ w for σ in {±1}. Since B_1 commutes with the old card and w generates W, B_1 acts on all W by the same scalar -σ. Indeed w and its adjacency image generate W, and both vectors have zero v coordinate. Thus P g=-σ g. If instead B_2 is symmetric, the analogous argument with g (which likewise generates W) gives the same relations after naming σ=P's sign on w. In both cases P preserves the supports of w and of g (the four tiny sites).

The sign σ=+1 is impossible. Then P negates g, so maps each tiny site to one of the opposite g sign. It cannot transpose the two y sites, or the two z sites, within their own type: each such pair has different card degree at v, since exactly one of its two sites is adjacent to the omitted x site. Thus P sends both y sites to the two z sites and conversely. Their paired card fingerprints are unchanged by the realignment. But the two old y card points lie on one common full-response line and the two old z card points on another. The y pair's full ones response and full diagonal resolvent entry are equal within the pair, because their coordinate projections to the full walk space are identical and their K projections are negatives of each other; similarly for z. The y and z full response values are distinct from each other, since a cross-pair coordinate difference is not in the span of the four disjoint balanced indicators. The two full-response lines therefore have different slopes. The two distinct y points (their card degrees differ) would have to be two distinct intersections of these same two lines. This is impossible over the rational-function field, by the ordinary paired-line formula recalled in section 3.

Consequently σ=-1, and P pairs opposite w signs. An opposite-sign pair in different full-degree bands is an opposite-cycle pair in the normalized w rotation; its two sites have the same deleted x incidence and different full degree, and cannot be matched. The only remaining sign-reversing involution on w pairs the two sites within each full-degree band. Thus if the W quadratic is irreducible, for **every** x omission both fixed w degree-band pairs have identical old card fingerprints. By symmetry, if V is also irreducible, for every w omission the fixed x degree-band pairs have identical old card fingerprints.

## 3. Two-way unchanged-pair reciprocity

Assume both characteristic quadratics irreducible. We use the exact rational full resolvent E=(tI-A)^(-1), a_i=E_ii, lambda_i=(E 1)_i. Denote by D_ij=(a_i-a_j)/(lambda_i-lambda_j) for any pair of different full responses. In a card at v, put r_i=lambda_i/lambda_v-E_vi/a_v and q_i=(a_i-a_v(E_vi/a_v)^2)/a_v+r_i^2. The paired fingerprint gives the line

    q_i=2(lambda_i/lambda_v)r_i+a_i/a_v-(lambda_i/lambda_v)^2.

For two distinct full-response sites i,j with identical card fingerprints, their point is the unique intersection of their two full lines. Solving gives

    E_vi+E_vj=lambda_v D_ij,
    E_vi-E_vj=(a_v/lambda_v)(lambda_i-lambda_j).

All denominators used here are nonzero rational functions (each lambda_v has leading term 1/t, each a_v has leading term 1/t; distinct full responses have nonzero difference).

Pick any fixed x degree-band pair p,q and any fixed w degree-band pair i,j. All four sites are globally distinct in full response since their signed types have size four. From section 2, the sum and difference identities apply at both p,q omissions to i,j, and at both i,j omissions to p,q, using the same old symmetric full resolvent E. Subtract the two first-direction sums and apply the two reverse differences:

    (lambda_p-lambda_q) D_ij
      = (E_pi-E_qi)+(E_pj-E_qj)
      = (lambda_p-lambda_q)(a_i/lambda_i+a_j/lambda_j).

Hence D_ij=a_i/lambda_i+a_j/lambda_j. Substitution into its definition and multiplication by the nonzero lambdas gives

    a_i/lambda_i^2 = a_j/lambda_j^2.

The reverse direction gives the same equality within p,q. Write the common values within these two pairs as theta_W and theta_X respectively. Then D_ij=theta_W(lambda_i+lambda_j) and D_pq=theta_X(lambda_p+lambda_q). Sum all four cross entries in both directions:

    (lambda_p+lambda_q) D_ij=(lambda_i+lambda_j)D_pq.

The response sums have nonzero leading coefficient 2/t, so theta_W=theta_X. The two selected pairs were arbitrary, therefore every site of both large endpoints has the same a_i/lambda_i^2. This contradicts the two distinct full-degree bands on each endpoint: expansion at infinity yields

    a_i/lambda_i^2=t-2 deg(i)+O(1/t).

Thus the two irreducible characteristic quadratics cannot occur in an ordinary deck candidate.

## 4. Exact profile count and audit

The diagonal gap of each two-by-two integer matrix is in {-2,-1,0,1,2}, and its discriminant is 16 plus the gap squared. The only square is 16 at gap zero. Hence the W quadratic is reducible exactly if k=a-eps, and the V quadratic exactly if d=a+eps. For each of the four (eps,a) choices exactly one of a±eps lies in {0,-1}; one pencil can have its endpoint diagonal equal to that value (two choices for the other endpoint diagonal), or both can have nonzero gaps. Both cannot be reducible. Eight of the sixteen tuples have both quadratics irreducible and are excluded above; the other eight still require a different argument at the endpoint with two unseen rational roots. The one-direction pairing theorem of section 2 holds whenever the unseen pencil is irreducible, also in these remaining tuples.

No full graph-order limit or bound on the exterior is used. The contractions from P to B_i involve the same realigned matched card and two permissible rational reflections. Changed paired points are not assumed at a high endpoint; the pointwise zero row is essential for the unchanged-cycle and intersection contradictions. In the rank-two subcase the movement support inclusion is used only at equality of the rank bound with a symmetric residual. The degree-band labels and opposite-cycle pair block are consequences of the earlier ordinary-card theorem, not assumptions on global color labels. For rank zero each commuting residual acts scalarly on the two-dimensional W because the signed generating direction is its eigenvector and the card adjacency image is independent. The reciprocal equations compare the same old full resolvent, regardless of which tiny transposition is used to obtain the realigned partner. All divisions are by nonzero rational functions as justified above. No conclusion about reducible unseen quadratics is made from conjugacy.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier paired-card and apex arguments, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank framework (retained proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) proposed a distinct-walk-sequence theorem; the two repeated tiny pairs here fall outside its advertised scope, full manuscript inaccessible in bounded direct review, no priority or correctness conclusion. Written self-audit only; independent mathematical review absent. Retain on research.
