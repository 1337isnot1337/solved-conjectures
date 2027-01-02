# Kelly–Ulam: all-length geodesic homomorphism transfers

2027-01-02. **Research only; general conjecture OPEN.** This note extends the two-doubled-site test of [ORDINARY-INVOLUTION-SKELETONS.md](ORDINARY-INVOLUTION-SKELETONS.md) and [ORDINARY-INVOLUTION-DEGREE-REFINEMENT.md](ORDINARY-INVOLUTION-DEGREE-REFINEMENT.md) from lengths two through four to arbitrary shortest-path lengths. Restricted reconstruction theorem, self-audited, no independent review or Lean verification. Priority unverified.

## Main conclusions

For any finite connected skeleton K of order n and fixed internal pair labels l,m in {0,1}, let G(u,v)=K[u:l,v:m] be the ordinary graph with two doubled distinct sites. If v,v' are automorphic in K and G(u,v),G(u,v') have the same ordinary vertex deck, their skeleton distances from u agree, say δ.

For δ>=3 the deck comparison forces equality of *every orientation-symmetrized internal-degree moment of shortest paths of total degree at most n−δ*. This is exact at all lengths, not an asymptotic or a fixed-order case. In particular, if the internal degree alphabet at position i across all oriented shortest paths of both placements is D_i, and

sum_{i=1}^{δ−1} (|D_i|−1) <= n−δ,

then the complete orientation-symmetrized internal-degree sequence census agrees.

**Consequent partial theorem.** Let K be a prime graph whose full automorphism orbits all have size two, with distinct degrees in distinct orbits. Suppose every nonempty adjacency block between two distinct orbits is a perfect matching (a signed two-lift with arbitrary extra edges inside individual pairs). Then every proper inflation of K by arbitrary nonempty internal graphs is reconstructible against arbitrary same-deck graph candidates. No restriction on signs or cancellation of signed adjacency powers is required.

More generally, in the setting of the previous two-point orbit note (singleton orbits permitted), a pair ambiguity is eliminated if there exists a quotient shortest path made entirely of nonconstant two-point cross-blocks, its chosen degree at each interior position uniquely identifies that orbit among the forward and reverse quotient layers, and the displayed interpolation budget holds for their degree alphabets. For quotient distance one or two, edge count or the degree-stratified common-neighbor test suffices under the same orbit-identification condition.

## A. Sources and prior art

Kelly's subgraph counting lemma for ordinary vertex decks is the only counting input. See e.g. the primary paper *Recognizing Trees From Incomplete Decks*, https://doi.org/10.1002/jgt.23274, introduction. For the relation between homomorphism profiles and graph isomorphism see Lovász, *Large Networks and Graph Limits*, §5.4 (author manuscript https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf). No assumption of reconstructibility of all tree homomorphism counts of arbitrary size is used.

Brignall–Georgiou–Waters, https://arxiv.org/pdf/1112.1509, Theorem 3.2, Lemmas 3.3–3.5 and Theorem 4.1 supply the recognized prime skeleton, known fiber types, and absent-deletion-type reduction. The prior two-point orbit note supplies the independent signed component flips and the M>=3 argument. The Nash-Williams neighborhood-degree census is credited in the prior degree-refinement note; Arvind–Köbler–Verbitsky https://arxiv.org/pdf/2406.09351, Lemma 4, proves its color-refinement-deck formulation. Their result is not a claim that arbitrary higher-round colors of the parent are reconstructible. The present transfer uses only actual counts of patterns on fewer vertices than the inflated graph.

Signed two-lifts are standard; Bilu and Linial, https://arxiv.org/abs/math/0312022 (published Combinatorica 26, 2006), use the signed adjacency block. The alternating threshold base in the family below is the classical connected antiregular graph; Merris, *Antiregular graphs are universal for trees*, https://doiserbia.nb.rs/ft.aspx?id=0353-88930314001M, gives the distinct-degree description (one repeated degree). Direct searches for twin inflation reconstruction, geodesic/caterpillar homomorphism deck counts, double-cover reconstruction and modular decompositions did not establish the specific theorem below. Sathiyabama–Monikandan generalized joins https://doi.org/10.1016/j.disc.2025.114881 remains relevant, but the full article was unavailable. The specific combination and its priority are unverified.

## B. Mixed homomorphism transfer

Realize G(u,v) on V(K) plus two extra vertices u*,v*, added as copies of u,v with the designated internal edge labels. All edges between the original vertices remain unchanged. The induced subgraph deleting v* is G(u)=K[u:l]; deleting u* is G(v)=K[v:m]; deleting both is K.

For a test graph T of order strictly less than n+2, define

H_T(u,v)=hom(T,G(u,v))−hom(T,G(u))−hom(T,G(v))+hom(T,K).

By inclusion-exclusion over the images, this is precisely the number of all (not necessarily injective) homomorphisms whose images contain *both* added vertices. Every hom count of a graph of order < n+2 is determined by the ordinary deck: partition the homomorphisms by their exact image subset of order at most |T|, and group by its induced isomorphism type; the proper induced-subset counts are given by Kelly's lemma. Thus equal candidate decks, with v,v' automorphic and fixed labels l,m, imply H_T(u,v)=H_T(u,v') for every such T. The individual single-inflation terms agree regardless of whether the root sites are adjacent.

The distance between the two added vertices equals dist_K(u,v). A path in K lifts between the two extra copies using its original internal vertices. Conversely a path in the inflated graph projects to a walk in K after removing consecutive repeats at the doubled sites, so cannot be shorter. For the path test T on δ+1 vertices, when δ=dist_K(u,v), H_T is twice the number of shortest u-v paths (only its endpoints have distance δ). If the other placement has greater distance the same test gives zero. Such a test is proper since δ<=n−1. It follows that equal decks force the distances to agree.

## C. All-length degree moments

Assume δ>=3. Start with a path of δ edges whose internal positions are 1,...,δ−1. Attach r_i>=0 additional leaves to internal position i, keeping the two original endpoints. Call the resulting tree T(r), so |T(r)|=δ+1+sum r_i. It is a proper test whenever sum r_i<=n−δ.

The only pairs of vertices of T(r) at distance δ are one leaf in the first endpoint cluster (r_1+1 leaves adjacent to position 1) and one leaf in the last endpoint cluster (r_{δ−1}+1 leaves adjacent to position δ−1). In particular all spine interior vertices and all intermediate-position leaves have eccentricity <δ. A homomorphism counted by H_T must send at least one leaf of each opposite cluster to the added vertices, in one of the two orientations. They cannot occur within one cluster (distance two). The internal spine images therefore lie in the original K and form the internal vertices of a shortest path between u and v, since even the projected endpoint walk has total length δ. All spine images are distinct; no edge can collapse along a shortest path.

For a fixed oriented shortest path with internal vertices x_i and skeleton degrees d_i, the first cluster can choose neighbors of x_1 in the inflated graph, including its designated extra vertex, with at least one leaf choosing that extra. Since x_1 is not adjacent to the other marked site (δ>=3), there are exactly

(d_1+1)^{r_1+1}−d_1^{r_1+1}

choices. The last cluster gives the analogous factor at x_{δ−1}. For positions 2≤i≤δ−2, shortest-path distance to each endpoint is at least two, so x_i is not adjacent to either added vertex, and its extra leaves have exactly d_i^{r_i} choices. Different leaves need not be injective, and their choices are independent. Neither internal pair indicator l nor m enters this count, because the relevant internal spine sites are distinct from u,v. Summing over all shortest paths in both orientations yields

H_{T(r)}(u,v)= Σ_{oriented geodesics}
  [(d_1+1)^{r_1+1}−d_1^{r_1+1}]
  [(d_{δ−1}+1)^{r_{δ−1}+1}−d_{δ−1}^{r_{δ−1}+1}]
  Π_{i=2}^{δ−2} d_i^{r_i}.

For δ=3 the two clusters are distinct and the middle product empty; no special correction is necessary.

The univariate polynomials q_r(z)=(z+1)^{r+1}−z^{r+1} have degree r and leading coefficient r+1. Their products in the outer variables, with ordinary powers in the inner variables, form a triangular basis for polynomials in δ−1 variables of total degree at most n−δ. For example, replace each variable's powers by linear combinations of q_s of index ≤ the original exponent; degrees never increase. Hence equality of all H_T implies equality for every such polynomial sum over oriented geodesics. This supplies the moment assertion. It is an orientation-symmetrized measure: no choice of a hidden orientation has been assumed.

If D_i is the union of possible internal-degree values in coordinate i of both oriented candidate path censuses, any point (a_1,...,a_{δ−1}) in their product can be isolated by the product of ordinary univariate Lagrange indicators on D_i. Total degree is sum_i(|D_i|−1), so the budget in the statement implies exact census recovery.

For δ=2 one may use the degree-polynomial result already proved, or the same hom transfer with a star of q leaves. The center must be a common neighbor of both added vertices, and its contribution is (d+2)^q−2(d+1)^q+d^q. This is a second finite difference with degree q−2; the proper tests q≤n determine the common-neighbor degree histogram. The degree polynomial argument is simpler and was already documented. For δ=1 the total edge count tests adjacency directly.

### Optional rooted-gadget extension

At any position i strictly between 1 and δ−1, one may also attach a connected rooted graph J_i, identifying its root with the spine position, with radius from its root at most min(i,δ−i)−1. Every new gadget vertex has distances from both original endpoints strictly less than δ. Distances between gadget vertices (including in different gadgets) are at most δ−2 via the spine or root. Distances to any leaf in either endpoint cluster are less than δ. Thus the only diametral pairs remain opposite endpoint-cluster leaves. The same transfer formula holds with extra factors hom(J_i,K;x_i), the number of rooted homomorphisms with root fixed at x_i; images cannot contain the added copies by the distance bound. Count all gadget vertices other than their roots toward the same proper-pattern budget. This supplies richer rooted features without assuming arbitrary iterated parent colors or an unbounded test size.

## D. Signed geodesics distinguish pair orientations

Let the automorphism orbits of prime K have size at most two. As in the preceding note, the two-point cross adjacency blocks are of form [[a,b],[b,a]]. Let Q be the orbit quotient, with an edge between distinct orbits if there is any skeleton adjacency across them. A nonconstant cross block between two-point orbits is a matching. Fix the two active pair orbits I,J and consider candidates (u,v),(u,v') with u in I and v,v' in J.

Suppose Q contains a shortest I-J path of length δ_Q using only matching blocks between two-point orbits. Lifting this path starting at u forces exactly one endpoint in J, say v. No path in K can be shorter than δ_Q (projection to Q can only shorten via same-orbit steps). Thus dist_K(u,v)=δ_Q. If dist_K(u,v') is larger, B separates them, so assume it is also δ_Q. Every geodesic for either candidate now projects to a quotient geodesic, with no stutters. Define forward layers L_i={O:dist_Q(I,O)=i, dist_Q(O,J)=δ_Q−i}; these are disjoint over i. In the reversed orientation, layer i is L_{δ_Q−i}.

If δ_Q=1, the matching gives different adjacency, so edge counts differ. For δ_Q=2 use the degree-stratified common-neighbor census: if the chosen middle orbit's degree distinguishes it among the middle layer, the marked sites have exactly one common neighbor of that degree for the lift reaching v, and none for the opposite v'. For δ_Q>=3 consider the degree sequence of the chosen matching-block path. If the degree in each coordinate distinguishes that orbit among L_i union L_{δ_Q−i}, then exactly one forward geodesic has this sequence for the reachable orientation and none for the other. No reversed geodesic has that sequence, since L_1 and L_{δ_Q−1} are disjoint and the first degree uniquely identifies an orbit in L_1. Thus the oriented degree sequence measures differ. If interpolation budget holds for D_i (even using the larger alphabets of all degrees in L_i union L_{δ_Q−i}), C forces a contradiction.

Now assume every orbit has exactly two vertices and distinct orbits have distinct degrees. Let q be the number of internal layer orbits in Q, at most n/2−2 (exclude endpoints I,J). Each forward layer is disjoint, and the reverse layers merely repeat the same sets in reverse order. Hence sum_i |D_i|≤2q≤n−4, and sum_i(|D_i|−1)≤n−δ_Q−3< n−δ_Q. The budget holds automatically. When every nonempty cross block is a matching, every quotient shortest path is of the required type. Q is connected because K is connected; the complete pair ambiguity is therefore eliminated.

To pass from the pair calculation to arbitrary nonempty fibers: BGW Theorem 3.2 recognizes K in any mate; Lemmas 3.3–3.5 recover the appropriate fiber types. BGW Theorem 4.1 directly reconstructs unless every nontrivial orbit contains a deletion type already present, which in the size-two orbit setting forces one doubled site per active orbit for two or more nontrivial fibers. For M>=3 the preceding independent-flip and deletion-third-site argument reconstructs. For M=2, this section reconstructs; arbitrary internal labels l,m were allowed. For only one nonsingleton of order>=3, apply BGW Theorem 4.1; if its order is two, degree separation and total edges determine the orbit. Therefore the stated all-proper-inflation theorem follows.

## E. Infinite family satisfying the hypotheses (including unbalanced signs)

For any r>=2, let the threshold base Q on vertices 1,...,2r have edges ij for i<j exactly when j is even. Its odd vertex 2a−1 has degree r−a+1; even vertex 2a has degree r+a−1. Choose *any* signed two-lift of Q: for each base edge choose either parallel or crossed matching between pairs. Add a vertical edge inside each even-indexed pair, none in odd pairs. Call the resulting graph K.

All vertices within each pair have equal degree, and the pair degrees are exactly the integers 1,...,2r, each appearing at one pair: odd pair degrees 1,...,r and the even pair degrees r+1,...,2r after the vertical edge. Thus any automorphism preserves each pair, and the global flip is an automorphism. These are precisely the vertex orbits, each of size two. Every nonempty cross block is matching, and the base is connected. K itself is connected: a path in Q lifts from any starting sheet, and a vertical edge allows switching sheet at an even vertex.

We verify primeness for every signing, not merely selected finite examples. If a module M contains a full pair, any adjacent base orbit must have both vertices in M (any outside vertex in it sees exactly one member of the full pair). Connectedness of Q propagates this to every orbit, making M all of K. Any nontrivial proper module must therefore contain one selected vertex per orbit in a support S of at least two orbits. For each distinct i,j in S, the unselected mate of i is outside M and has adjacency to the selected vertex at i equal to its vertical edge indicator l_i. If l_i=1, this outside mate must see the selected vertex at j, so ij is a base edge, and by matching symmetry the unselected mate of j sees the selected vertex at i. Since it is outside M, l_j=1. Consequently S consists entirely of even pairs or entirely of odd pairs. Moreover, for any base orbit k outside S, if it is adjacent to at least one orbit of S, one of its two outside vertices sees a selected vertex in M, hence must see them all. Thus k is adjacent in Q to every orbit of S; S must be a module of Q. But any two distinct odd vertices of the threshold base have different neighborhoods among the even vertices, all outside S if S is odd; and distinct even vertices have different neighborhoods among the odd vertices, all outside S if S is even. Such S cannot be a module. This contradiction proves K prime.

The family thus satisfies the theorem for all r and every signing, including arbitrary choices on cycles; sign balance is not imposed. For r>=2 the base contains the triangle 1,2,4, so unbalanced signings exist. This is an explicit all-orders family of prime skeletons, not a numerical verification. No assertion is made that the family was absent from prior reconstruction work, nor that all its members defeat every earlier test.

## Audit and next step

The proof uses homomorphisms of proper order only, even at the interpolation limit; exact value n−δ makes |T|=n+1, still one below parent n+2. Inclusion-exclusion counts maps touching both added vertices, not maps of merely labeled original sites. Diameter constraints control where roots can appear, so there is no assumed rooted ordinary deck. The geodesic degree census includes both orientations, and the disjoint quotient layers prevent reverse-orientation confusion in the theorem. Prime verification in E checks every possible module using pair membership and base adjacency, independently of signs.

Remaining cases include constant complete cross blocks giving shorter quotient routes than any signed route, nonseparating degree labels and insufficient moment budget when singleton orbits are numerous. The optional rooted gadgets can separate some repeated middle labels. General Kelly–Ulam remains OPEN. Keep on research under #2397 until consolidated materially significant independent review.
