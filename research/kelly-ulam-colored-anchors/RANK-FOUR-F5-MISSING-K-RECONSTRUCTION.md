# Reconstruction for the seven-type F5 core without its pure k type

28 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643): if two finite simple graphs have matched ordinary vertex-deleted decks, ordinary walk corank four, and rank-four aligned adjacency difference of the seven-type F5 core missing pure k, then they are isomorphic. Arbitrary nonempty signed blowup multiplicities and arbitrary unchanged exterior are allowed. The [previous reduction](RANK-FOUR-F5-MISSING-K-REDUCTION.md) reconstructs the simultaneous two-site f/k case by transpositions and excludes all other cases except a specific two-site k residual. This proof excludes that residual using the irreducible quadratic's two conjugate invisible eigenvalues and the exact compressed cycle obstruction. Not general corank four or Kelly–Ulam. Self-audited only, no independent review, formal verification or priority claim.

## 1. Exact residual and a matched leaf card

Use the notation and established conclusions of the previous reduction. The original matrices A,A' have aligned discrepancy

    D=f odot h+k odot g,

common invisible space K=span(f,h,k,g) with four mutually perpendicular columns, and distinct two-plane polynomials p,q (disjoint roots). Here odot is the symmetric dyad. The supports X=supp f, J=supp k, Z=supp g are disjoint, of sizes four, two, four respectively. The h support Y has size six. Exactly two of its sites are J, with equal h signs and opposite k signs; two others are the mixed g pair in Z, with equal h signs opposite to the J signs; the last two are pure h, with opposite h signs. The two pure g sites in Z are outside Y. The columns are balanced and every nonzero entry is ±1. Full all-ones walk responses repeat only on J. The preceding common extension argument established

    A k=r k-g, A g=r g-2k, q=(z-r)^2-2, r in {0,-1}.

The monic q has two distinct irrational conjugate roots theta_+=r+sqrt(2) and theta_-=r-sqrt(2). The p-plane span(f,h) is invariant and has the other two distinct invisible eigenvalues with no shared root. These are exact spectral statements on K, not assumptions about the full adjacency spectrum.

The literal transposition of the J pair reverses the second switch and relabels A' to A'', with

    A''-A=f odot h,
    (zI-A'')^(-1)-(zI-A)^(-1)=f odot h/p.

Actual card matching is retained at every f omission (the transposition fixes those labels). Full matched diagonal resolvents and all-ones responses are equal, also after this realignment, as the displayed scalar rank-two difference shows. Fix any v in X. The preceding reduction proves that the changed paired local support is Y, and that compression of any actual old-to-new card permutation U through unchanged paired points gives one even cycle containing all six changed sites. To recall why the repeated J pair does not invalidate this: a changed one-cycle is impossible, and a compressed two-cycle with distinct full response slopes is impossible by distinct line intersections. A two-cycle confined to J would have two equal h signs, incompatible with the one-coefficient signed sum. Moreover the h restriction to every compressed cycle belongs to K. The subspace supported on Y is span(h,k); a cycle confined to J would require h proportional to k there, impossible from the two h/k ratios. Any other cycle has h coefficient one, with membership 1±beta in the two types on J, both binary, hence beta=0 and occupies the entire support. These facts refer to compression of actual permutations, not an assumed arbitrary matching.

## 2. Rational residual symmetry rotates at both conjugate roots

The reflection Q_h negating h and fixing h-perpendicular conjugates A to A'' and fixes the omitted leaf v. Its survivor block is denoted Q. It has movement rank one and is rational since h is an integer column of squared norm six:

    Q=I-h h^T/3.

Let A_v be the old deleted adjacency and B=Q U. Then B is a rational orthogonal matrix commuting with A_v and fixing its all-ones column; U=Q B. Thus B fixes its full card walk space and is orthogonal on each invisible card eigenspace. By the apex zero-extension argument in the prior reduction, all invisible card eigenspaces have dimension at most one except possibly those at the two q roots theta_+,theta_-, which each have dimension at most two. The old full q eigenlines vanish at v and restrict to invisible card eigenvectors.

At theta_+ and theta_-, the invisible card eigenspaces are defined by the equations (A_v-theta I)x=0 and 1^T x=0 over Q(sqrt(2)). Galois conjugation of this field bijects the two solution spaces over that field, and the real dimensions agree with those obtained by row reduction over the field. Since B is rational, it acts on these two spaces by conjugate matrices in conjugate field bases. In particular their B-restriction characteristic polynomials are conjugate; also the condition that B-B^T is zero on either space is equivalent to its condition on the other (apply the field conjugation to the rational action of B-B^T on those bases). Hence either neither contributes skew rank, or both do. A real orthogonal action on a space of dimension at most two with nonzero skew has dimension two and skew rank two. We conclude that rank(B-B^T) is either zero or four.

The exact skew identity is

    U-U^T=(Q-I)B-B^T(Q-I)+(B-B^T).

Since the first two terms have rank at most one, rank(U-U^T)<=2+rank(B-B^T)<=6. The compressed six-cycle proved in section 1 requires an actual permutation cycle containing all six changed sites, with skew rank at least four (a cycle of length ell contributes 2 floor((ell-1)/2) to skew rank). Thus B must have skew rank four; both q card invisible spaces have dimension two and rotate nontrivially. Their two restricted full q eigenvectors span k,g in survivor coordinates, so

    span(k,g) is contained in range(B-B^T).

If rank(U-U^T)=6, equality in the rank-sum bound also implies

    h and range(B-B^T) are contained in range(U-U^T).

Indeed the sum of the ranges of the three terms in the skew identity has dimension at most six and contains the six-dimensional skew range of U, hence equals it. The first term's range is span(h), since B is invertible.

## 3. Rule out rank four and separate extra cycles

If U has skew rank four, the actual cycle containing the six changed sites must have length six, exactly on Y, and all other permutation cycles have length at most two. Q acts only on Y, so B=Q U is block diagonal there and agrees with an involutory permutation off Y. Its skew range is therefore supported on Y. This contradicts the inclusion of g in that range, since g is nonzero on the two pure g sites outside Y.

Thus rank(U-U^T)=6. Its actual cycle containing Y has length six, seven or eight. If length seven, all rank is exhausted by that cycle but rank saturation requires its support to contain the whole g support as well, including both pure g sites. This is impossible with only one extra site.

Suppose the cycle has length six. It is exactly Y, and the remaining two dimensions of skew range come from exactly one additional non-involutory cycle of length three or four. All others are fixed points or transpositions. On the additional cycle, Q is identity, so B has one nonreal conjugate eigenvalue pair from its actual permutation action, of sum -1 for length three or zero for length four. These eigenvalues belong to the B action on the two rotating invisible q spaces from section 2. At least one of their two quadratic rotation characteristic polynomials consequently has trace -1 or zero; field conjugation shows that the other has exactly the same trace (this trace is rational). Nonreal eigenvalues cannot come from any other invisible space or from the fixed card walk space.

The action of B on Y is Q_h times the six-cycle. Its skew rank is exactly two because B has total rank four and the other cycle contributes two. Its only nonreal eigenvalue pair therefore has sum -1 or zero, and all four remaining eigenvalues there are ±1. Its trace must be an integer. But direct trace on Y gives

    trace(B_Y)=trace(U_Y)-(1/3)h^T U_Y h=-(1/3)h^T U_Y h.

Around a six-cycle with three plus and three minus signs, the number of sign transitions is 2,4 or 6, so h^T U_Y h is 2,-2 or -6 respectively. Only the last gives an integer trace. It means the h signs alternate, so U_Y h=-h. Then Q_h reverses this real eigenvalue alone and fixes the full h-perpendicular space, which is invariant under U_Y. In particular both nonreal planes of the six-cycle are unchanged, giving skew rank four on Y, not two. Contradiction.

The only remaining actual cycle is therefore of length eight, with all other cycles involutory. Its eight sites are exactly the six changed h sites together with the two pure g sites, by skew saturation and the nonzero g support on both.

## 4. The eight-cycle forces incompatible line intersections

On that actual eight-cycle put N=range(U-U^T), the six-dimensional nonreal space. It is the space perpendicular to its constant and alternating columns (the two real eigenlines of an eight-cycle). We identify h,k,g with their restrictions to the cycle. The saturation in section 2 gives h,k,g in N, and k,g in range(B-B^T). In particular the two J positions have the same parity around the cycle: k has opposite signs at those two positions and is perpendicular to the alternating column.

Since on N the permutation U has no eigenvalue ±1, define

    x=(U-I)^(-1)h,    y=(U+I)^(-1)h

on N. Both are real vectors. Orthogonality of U gives h^T x=-||h||²/2 from Ux=x+h, and h^T y=||h||²/2 from Uy=h-y. Substitution in B=Q_h U shows Bx=x, By=-y. The two vectors are consequently perpendicular to range(B-B^T): each is a real ±1 eigenvector of the orthogonal B. In particular k^Tx=k^Ty=0, so x and y have equal respective values at the two J positions.

Order the eight positions cyclically so U sends i to i+1. If the two J indices are i,j with even difference, the relations

    x_(l-1)-x_l=h_l,    y_(l-1)+y_l=h_l

give, by telescoping along the arc from i to j,

    sum_(l=i+1)^j h_l=0,
    sum_(l=i+1)^j (-1)^l h_l=0.

For the second identity use the same parity of i,j and equality of y at them. Thus each parity separately has signed sum zero along that arc, and also along the complementary arc (since h is perpendicular to constant and alternating columns). The h signs at the two J sites are equal and nonzero. Normalize that common sign to +1 for the following elementary count. A length-two arc ending at a J site would have just its terminal +1 among positions of that parity, impossible. The two even arcs must therefore both have length four. Each has one further position of the J parity, whose h sign must be -1. Consequently the four positions of the J parity have h signs +,+,-,-.

The opposite-parity four positions have signs +1,-1,0,0, because h has three plus and three minus signs and the two zero sites are the pure g pair. Each length-four arc contains two such opposite-parity positions and their h sum must be zero. Therefore one arc contains both zero sites, and the other the +,- pair. On compressing through the two unchanged pure g sites in the first arc, the compressed permutation contains a path

    J site i -> changed site m -> J site j,

where m is the single intervening nonzero h site of their parity. It remains to exploit that the two J responses actually coincide, without incorrectly treating them as distinct slopes.

Let lambda_l=1^T(zI-A)^(-1)e_l be the full ones response and a_l=((zI-A)^(-1))_ll the full diagonal response. Write J={i,j}. Since e_i-e_j is a signed multiple of k in K, the two main-space projections of e_i,e_j coincide. On the p-plane their projections are equal as well (f vanishes there and h signs coincide). On the q-plane their projections are opposite (g vanishes at the k pair and k signs negate). The diagonal resolvent is the sum of its main and two invariant-plane quadratic forms, hence a_i=a_j. The ones responses satisfy lambda_i=lambda_j, as already known. At the omitted leaf v, the difference of the full v-row entries at i,j is a signed multiple of ((zI-A)^(-1)k)_v=0, because the q-plane is supported outside X. The identical property holds for A'' (its q-plane is unchanged), and the full diagonal/ones responses of both matrices agree under the realignment. Thus the paired local old points at i,j are identical, and the paired local new points at i,j are identical. This follows directly in the [paired-line coordinates](RANK-TWO-LINE-INTERSECTION-CYCLES.md) from equality of lambda_i, a_i and the old/new v-row entries; it is equality of whole points, not just their slopes.

Each changed old and new point for a site lies on its fixed full-response line w=2(lambda_l/lambda_v)r+a_l/a_v-(lambda_l/lambda_v)^2. The two J sites have a common line. The changed intermediate m has different full ones response by the exact repetition classification (only the J pair repeats), so its line has different slope. The compressed path i→m→j means the old point at i equals the new point at m, and the old point at m equals the new point at j. These are two intersections of the common J line with the line at m. They are distinct because old/new at m differ (and likewise at i,j). Two nonparallel affine lines over the real rational function field cannot have two distinct intersections. Contradiction.

All possibilities for the actual card permutation are exhausted. The final two-site k branch is impossible. Combined with the prior reduction, this establishes reconstruction for the whole seven-type F5 missing-pure-k core, including the simultaneous sparse transposition case.

## 5. Audit, sources and open boundary

All spectral conjugation in section 2 is on the actual invisible eigenspaces of the deleted adjacency, defined over Q(sqrt(2)), with no assumption of the full spectrum being simple. The rational reflection and rational permutation are essential for carrying the rotation trace between the two conjugate roots. The trace proof in section 3 does not infer individual rotations from the total rank alone: it uses the two exact two-dimensional rotating invisible spaces and the rational trace of the extra permutation cycle. Skew saturation includes h and the B-skew range only when the upper rank bound is attained; the rank-four case instead uses exact block support to exclude g. The eight-cycle real eigenvectors are explicit solutions on its nonreal space; the signs and parity restrictions are integer identities along the actual cycle, and the final collision uses exact equality of both repeated paired points. No comparison of distinct-response slopes is made for the k pair itself. There is no enumeration of parent graph orders or assumption about exterior vertices.

The signed-core classification and coordinate basis derive from [Stanić's accepted paper, Thm 4.3](https://amc-journal.eu/index.php/amc/article/download/3666/2272). [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits earlier spectral-frame and low-corank approaches, with its retained full proof inaccessible and general problem still open. The current primary-source review included [Farrugia arXiv:2612.33579](https://arxiv.org/abs/2612.33579), a different walk-matrix result at corank two. Also surfaced an April 17 2026 claimed universal proof by Jianming Wang, “A Proof of the Graph Reconstruction Conjecture via Ordered Vertex Feature Sequences,” [OpenAIRE metadata and abstract](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359), DOI 10.5281/zenodo.19642359 with multiple related versions. Direct Zenodo, DOI and DataCite reads were unavailable and OpenAIRE direct read showed bot protection; the full proof could not be inspected. It is a claimed prior resolution, not a verified resolution; no conclusion on its validity or priority is drawn from the abstract. Current reviewed problem records still mark the universal conjecture open. Other signed cores and rank-two ambiguities remain unresolved. No priority claim and no independent review or formalization; retain on research pending the publication procedure.
