# Ordinary-card point–line incidence and closed-walk refinement

1 January 2027. Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Proposed general reconstruction certificates, not a resolution. This strengthens [iterated residue refinement](ORDINARY-CARD-ITERATED-RESIDUE-REFINEMENT.md) using the paired closed-walk and open-walk data on each ordinary card occurrence. No consistent labels between different cards, full walk rank, simple spectrum, or bounded response multiplicities are assumed.

## 1. Paired full fingerprints and one actual card

Keep the notation of the preceding proof: full characteristic polynomial p, full walk denominator P, full numerator f_i=P[(zI−A)^(-1)1]_i, omitted vertex v, actual card adjacency A0, p0=det(zI−A0), R0=(zI−A0)^(-1), y=R0 1, and unknown binary neighbor vector b. In addition, let p_i be the characteristic polynomial of the card omitting full occurrence i. The ordinary deck gives the multiset of *pairs* (f_i,p_i) by the classical Godsil–McKay rooted-walk reconstruction: f_i is recovered on the very same occurrence that gives p_i. Remove the chosen v occurrence once.

Write T=R0 b and B=b^T R0 b=z−p/p0. If actual card vertex j corresponds to surviving full occurrence i, the block inverse over the rational-function field gives both

    f_i = P y_j + f_v T_j,
    p_i/p = (R0)_{jj} + T_j^2/(z−B).

The second identity uses the diagonal entry of the full resolvent, which is p_i/p by the cofactor formula. The denominator z−B=p/p0 is nonzero as a rational function, so there is no evaluation at a singular spectral parameter. Eliminating T_j yields the following necessary assignment equation:

    p_i − (p0/f_v^2) f_i^2
      = −(2 p0 P/f_v^2) y_j f_i
           + (p0/f_v^2)(P y_j)^2 + p (R0)_{jj}.            (1)

All terms are known functions in Q(z), and f_v is nonzero (monic).

## 2. A point–line incidence graph over Q(z)

Define for each surviving full occurrence i the affine point

    X_i = f_i,
    Y_i = p_i − (p0/f_v^2) f_i^2,

and for each actual card vertex j the nonvertical line

    Y = m_j X + a_j,
    m_j = −(2 p0 P/f_v^2) y_j,
    a_j = (p0/f_v^2)(P y_j)^2 + p (R0)_{jj}.

The actual assignment is a perfect matching of occurrences in the incidence graph defined by (1). Incidence can be tested by clearing polynomial denominators. Additional necessary edge tests are cheap: the full degree d_i minus actual card degree d_j must be 0 or 1; the implied transfer (f_i−P y_j)/f_v must have reduced denominator dividing Q_b and leading Laurent coefficient d_i−d_j; and all its Laurent coefficients through length n−2 must be nonnegative integers bounded by the counts of all card walks from j (since b lies in {0,1}^{n−1}). The prior residue labels give further necessary tests if available. No assertion that any perfect matching produces a valid graph is needed.

Merge identical points into point types of multiplicity s_i, and identical lines into line types of multiplicity t_j. Same point means exactly the same pair (f_i,p_i); same line means exactly the same pair (y_j,(R0)_{jj}), because the slope multiplier is nonzero and p is nonzero. In particular each point type has one full degree, each line type one card degree. For the merged graph use the incidence and edge tests that depend only on these types; a more discriminating vertex-specific test can be used in the unmerged assignment graph instead. Every true completion determines a nonnegative integer flow x_{ji} on the merged bipartite edges with row sums t_j and column sums s_i. At least one such flow exists.

**No four-cycle theorem.** The merged incidence graph has no 4-cycle. Two distinct points lie on at most one nonvertical affine line over any field: if their first coordinates agree and second coordinates differ, no such line contains both; otherwise subtracting their equations determines the slope uniquely, then the intercept. Deleting edges by necessary typewise tests cannot create a 4-cycle. This argument needs neither real ordering nor simple roots. Distinct point types with identical f but different p cannot even share a line.

In particular every cycle that could change the assignment of distinct types has length at least six. This contrasts with the all-open-walk residue groups, where a complete bipartite ambiguity is allowed.

## 3. Forest-flow and exchangeability certificates

If the merged incidence graph is a forest, its feasible type flow is unique: the difference of two flows has all row and column sums zero, so a leaf edge carries zero difference; remove it and repeat. This holds for arbitrary multiplicities, even if some feasible edges have zero flow. In general the same elimination forces all bridge-edge flows, and every connected component has fixed total inventories.

For a line type L, its number of omitted neighbors is

    N_L = sum_i x_{Li}(d_i−d_L).

If its flow is uniquely determined, N_L is known. Two sufficient reconstruction conditions are:

* The merged incidence graph is a forest and every line fiber is either all-neighbor, all-nonneighbor, or a subset of a single actual-card twin class.
* More generally, all possible type flows give the same N_L for every line type, and every non-saturated line fiber is a subset of a single actual-card twin class.

Proof: all feasible binary b vectors have the same neighbor counts in each line fiber. A saturated fiber is pointwise forced. For a fiber contained in a twin class (vertices have identical neighbors outside their pair), permutations of that fiber are automorphisms of the actual card. A binary assignment of a fixed number of neighbors within the fiber can be mapped to any other by such a permutation. The fibers are disjoint, so the product sends one b to the other, and extends by fixing v to an isomorphism of the full graphs. Singleton fibers automatically satisfy the condition. This includes arbitrary graph order and residual dimension. If a repeated line fiber is not exchangeable, the flow alone does not identify which vertices are neighbors.

An entirely explicit sufficient test of count invariance, even in a cyclic graph, is that every simple cycle passes through each of its line vertices via two point types of equal full degree. A balanced difference flow decomposes into signed alternating simple cycles: orient edges with positive differences from line to point and negative differences oppositely, weight by absolute value, and cancel directed cycles in the resulting circulation until no edge remains. Each cycle changes a line's neighbor count by the difference of the two full degrees (the card degree cancels), zero under this test. Thus all line counts are invariant. Alternatively minimum and maximum possible N_L are finite transportation problems on the known graph, providing an exact stronger certificate with no assumption that every feasible flow is a graph.

## 4. Feed forced inventories back into the spectral loop

Even without the twin hypothesis, a uniquely fixed type flow gives the sum of full numerators assigned to each actual line fiber L:

    F_L = sum_i x_{Li} f_i.

Use just this sum in equation (2) of the [iterated refinement](ORDINARY-CARD-ITERATED-RESIDUE-REFINEMENT.md):

    1_L^T R0 b = (F_L − P sum_{j in L} y_j)/f_v.

This adds the line indicator to the invariant observation space and can recover more than neighbor counts. In a connected component of the occurrence-level matching graph the full inventory is fixed even without a unique matching, so its card-side indicator provides the same observation. In any feasible flow, removing impossible edges only strengthens these deductions: an edge that belongs to no perfect matching of the expanded occurrence graph can never be used. Determine such edges by testing for a perfect matching after forcing that edge. Connected components can then split, and each known component sum is valid for every completion. After enlarging the invariant observation space, recompute the residual modulus, prune edges inconsistent with the refined labels or forced bits, and repeat (only strict edge removals or invariant-space enlargements are needed for termination). No inter-card alignment is introduced; all computations work on one actual card and the deck's multiset of fingerprints. The resulting loop offers a way to attack the earlier fixed point even when response residues alone give no new groups.

## 5. A second, linear observation from closed-walk group sums

Let U, b_obs, K and Q=Q_res be as in the preceding refinement. Write t=R0 b_obs and h=R0 b_res with b_res in K. Let R be any actual card subset whose assigned full inventory of paired fingerprints is known, for example a residue group, a fixed-flow line fiber, or an occurrence matching component. Summing the second block-inverse identity gives the known function

    S_R=(z−B)(sum_{i assigned to R} p_i/p − sum_{j in R}(R0)_{jj})
                         − sum_{j in R} t_j^2
        = 2 t^T D_R h + h^T D_R h,

where D_R is the diagonal coordinate projector onto R. Only the sum of the full p_i is needed (do not infer it from an open-walk polynomial sum alone). For a card eigenvalue mu not a root of Q, h is regular there. The residue at mu is therefore the *linear* observation

    Res_(z=mu) S_R = 2 <D_R E_mu b_obs, (mu I−A0)|_K^(-1) b_res>.

Here E_mu is the orthogonal card spectral projector, and the inverse restricted to K exists since mu is not a root of Q. The observation is exact also for repeated eigenvalues. In particular, differences of feasible residual vectors are perpendicular to all

    ((mu I−A0)|_K)^(-1) Proj_K D_R E_mu b_obs.

If these vectors span K, b is unique; if their common nullspace intersects the unforced-coordinate support only in the twin-difference space, the preceding twin certificate applies. Algebraic coefficients may be handled over the splitting field or by rational coefficient expansion; this is a finite exact check, not a numerical pole estimate.

When Q has degree one, Q=z−lambda with rational (necessarily integer) card eigenvalue lambda. On K the restricted inverse at mu is multiplication by 1/(mu−lambda). Consequently each such observation determines the inner product of b_res with Proj_K D_R E_mu b_obs, a vector in a single eigenspace. This is an invariant observation on K, so projecting onto its span (and using Galois conjugates or rational coefficient expansion for rational computation) is compatible with the preceding spectral-refinement step. More generally for multiple hidden eigenvalues, these are linear constraints but their span need not be invariant; one must not project onto its invariant hull without additional observations. One may retain the constraints and use them directly to prune possible binaries. This avoids claiming that residues at a hidden pole separately determine its mixed and squared terms.

## 6. Audit and attribution

The underlying full-deck paired open-walk coefficients are classical Godsil–McKay [1981, Theorem 2.4](https://users.cecs.anu.edu.au/~bdm/papers/SpectralReconstructibility.pdf); the diagonal closed-walk generating function is elementary from the cofactor identity, also used in Hagos [2000](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r12). Wang–Wen–Guo [2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) gives strong known rooted generalized-cospectral transform criteria, and Sciriha–Borg [2024, DOI 10.1016/j.laa.2023.08.009](https://www.um.edu.mt/library/oar/handle/123456789/116150) studies supplementation of a feasible labelled card by eigenspace invariants. Neither ordinary cofactor formula nor block inverse is a novelty claim. Fresh bounded searches on graph reconstruction, associated open and closed walks, one-card spectral extensions, and assignment matching found these related primary papers; no identical combined incidence/flow/residue certificate verified. The 2024 paper's repository abstract and publisher section snippets were read, not its entire proof. No novelty or priority certification; general prior-art record remains in the campaign issue.

Audit: points and lines over Q(z), so denominator clearing is exact; no false matching is excluded by the necessary tests. Distinct types are merged only with equal data relevant to chosen typewise tests. The quotient graph has multiplicities, not an assumed unique matching on individual vertices. Bridge/forest and cycles arguments concern differences of flows, not arbitrary graph assignments. Every new observation uses a determined inventory sum, including closed polynomials separately. U and K are invariant before linear residue extraction, not after an unjustified closure. General non-exchangeable fibers, alternating cycles with degree changes, and insufficient linear observations remain genuine obstructions.

Self-audited proposed structural criteria and an ordinary-card refinement method; no independent mathematical review or formal verification. General Kelly–Ulam remains open. Keep on research pending review.
