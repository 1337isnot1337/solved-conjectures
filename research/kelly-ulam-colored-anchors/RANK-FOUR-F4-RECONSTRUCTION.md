# The full maximal F4 rank-four discrepancy branch is reconstructible

28 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For any two finite simple graphs with equal ordinary vertex-deleted decks, aligned by a matching of deleted card occurrences, suppose their common all-ones walk-invisible space has dimension four and their rank-four signed adjacency difference has Stanić's **full F4 eight-projective-type core**. Then the graphs are isomorphic. Arbitrary signed class multiplicities and arbitrary unchanged exterior are permitted. The earlier scalar-pencil case gives a literal conjugating permutation. This note excludes every nonscalar case, using a short actual-card permutation argument instead of a search over graph order. The unrestricted conjecture, smaller signed cores and other rank-two/rank-four alternatives remain open. Written self-audit only, no independent review, formal verification or priority claim.

## 1. Reductions already proved

The exact F4 coordinates, quadratic pencils and nonscalar spectral decomposition were established in [the corrected F4/F5 pencils](RANK-FOUR-F4-F5-PENCILS.md) and [the nonscalar F4 core theorem](RANK-FOUR-F4-NONSCALAR-CORE.md). The scalar branch is closed in [RANK-FOUR-F4-SCALAR-RECONSTRUCTION.md](RANK-FOUR-F4-SCALAR-RECONSTRUCTION.md). In particular this proof does **not** use the erroneous scalar-D-squared deduction that was removed by the audit correction. We now assume a nonscalar ambiguity.

Use signed coordinate columns f,h,k,g, with eight projective row types

    g, k, h-k, h, h+g, h+k, f, f+k.

Each row is the indicated coordinate vector multiplied by its individual sign. The difference is

    D=A'-A=f odot h - f odot g + k odot g,

where odot is uv^T+vu^T. Define h_0=h-g/2,k_0=k-f/2. The exact nonscalar reduction gives the mutually perpendicular columns f,g,h_0,k_0 and

    D=f odot h_0+k_0 odot g,
    T=(zI-A')^(-1)-(zI-A)^(-1)
      =f odot h_0/p+k_0 odot g/q,

with distinct monic quadratics p,q with disjoint real root sets. All full walk responses are distinct.

Write F_0,F_1 for the two pure f and f+k classes, G_0,G_1 for pure g and h+g. Each is a two-site opposite-sign pair. Let X=F_0 union F_1, Z=G_0 union G_1. The pure h class H has two sites, the pure k class similarly, and there is one site each of h+k,h-k, denoted m_+,m_-. Write H_* = H union {m_+,m_-}, four sites, and K_* similarly for pure k. There are fourteen active sites in total but graph order and exterior are not bounded.

By [the degree-band theorem](RANK-FOUR-F4-DEGREE-BANDS.md), each G_i contains one site at full degree l_g and one at l_g+1, with opposite g-sign orientations for the two pairs. H_* also has degrees in this band; its degree multiset contains one site at one level and three at the other. Each F_i analogously has adjacent degrees and the K_* multiset is of the same one/three form in that band.

For every omitted vertex v in X, every actual old-to-new card permutation U has exactly two non-involutory cycles, each of length four, covering Y=H_* union Z. In particular U restricts to a bijection of Y and conjugates the actual A[Y] to A'[Y], regardless of what it does on the exterior of Y. Each cycle mixes a single G_i pair at opposite positions with an opposite pair of H_* sites. This H_* pair has opposite h signs. These were derived by saturation of the movement plane span(h_0,g) into the skew range of U, and orthogonality of its shift; they are properties of actual card isomorphisms, not arbitrary fingerprint matchings. All of these claims hold symmetrically after exchanging f,g and h,k, since the defining D is invariant under that exchange, and h-k row signs can be absorbed.

## 2. Choose the arm with opposite h signs on the two mixed sites

The evaluations at the two singleton mixed sites are

    at m_+: (h,k)=(s,s);
    at m_-: (h,k)=(t,-t),   s,t in {+1,-1}.

Exactly one of the h and k columns has opposite signs on these two sites and the other has equal signs. By exchanging f,g and h,k if needed, assume the h signs are opposite and the k signs equal. Simultaneously negating all four coordinate columns leaves D and T unchanged, so also assume the two mixed k signs are both +1. This is a harmless representation choice, not a switching operation on A or A'.

Then the pure h pair H must contain one positive and one negative h sign: the h column is balanced, the two mixed signs cancel, and the h+g pair also has opposite signs. Thus H_* consists of two mixed sites m of opposite h signs, both k=+1, and two pure sites z of opposite h signs, both k=0.

On the fixed induced subset Y=H_* union Z there is no f support, and k_0=k there (since f=0). The only D differences between H_* and the G pairs are therefore at the two mixed sites. For any G_i let its two sites be u,w with g_u=+1,g_w=-1, and for either mixed site m the binary adjacencies are exactly

    A(m,u)=0, A(m,w)=1,
    A'(m,u)=1, A'(m,w)=0.

For either pure h site z, all its adjacencies to Z are unchanged between A and A', because k_z=0 and f is absent. No further unknown entries of A[Y] need be specified.

## 3. At most two restricted permutations can conjugate the fixed induced pair

Every actual card restriction on Y has the two mixed 4-cycles from section 1. First it is impossible for the two mixed sites m_+,m_- to occupy the same opposite pair on one cycle. If they did, the other opposite pair on that cycle would be a G_i pair. The two mixed sites have identical A adjacency to that G pair by the equal k sign. Under the purported isomorphism, the mixed opposite pair maps to the G pair and the G pair maps to the mixed pair. Thus the two G sites would have identical A' adjacency to the mixed pair. But their A' adjacencies are respectively both one and both zero by the displayed equations. Contradiction.

Consequently each H_* opposite pair must consist of one mixed site m and one pure h site z. Their h signs must be opposite. Since the two mixed sites have opposite h signs and the two pure sites have opposite h signs, their pairing is **unique**: each mixed site pairs with the pure site of opposite h sign. There are only two possible assignments of these two fixed H_* pairs to the two G pairs G_0,G_1.

For any one such assignment, the direction of each of the two four-cycles, if it gives an isomorphism, is uniquely determined by an unchanged adjacency in the fixed A[Y]. Indeed write its opposite pairs as {u,w} (g signs +,-) and {m,z} (mixed and pure). There are precisely two oriented four-cycles with these opposite pairs:

    U=(u,m,w,z)   or   U=(u,z,w,m).

In the first case adjacency preservation gives

    A(z,u)=A'(U z,U u)=A'(u,m)=1,
    A(z,w)=A'(U z,U w)=A'(u,z)=A(z,u)=1.

In the second case it gives

    A(z,w)=A'(U z,U w)=A'(w,m)=0,
    A(z,u)=A'(U z,U u)=A'(w,z)=A(z,w)=0.

As the z-to-G entries are unchanged, both orientations cannot preserve adjacency for the same fixed induced pair. This holds separately on each cycle, even if cross-cycle adjacency further rules out a choice. Hence for each of the two assignments there is **at most one** possible permutation on Y; altogether at most two.

This count is independent of which vertex of X was omitted: the two induced graphs on Y and their aligned labels are fixed across every one of those four deletions.

## 4. Four distinct restricted permutations are required by the actual deleted cards

The four vertices of X comprise two types F_0,F_1, each with f signs +1 and -1. For an omitted v in F_0, its D-row on Y is f_v(h-g), so exactly H_* and G_0 change adjacency while G_1 entries are unchanged. For v in F_1 it is f_v h, so H_* and G_1 change adjacency while G_0 entries are unchanged.

In either deletion the 4-cycle containing its adjacency-changing G pair has all four apex entries changed. In the matching of local degrees along that cycle, if s_i=D_{vi}=±1 and d_i is full degree,

    d_i - d_{U i}=-(s_i+s_{U i})/2.

The signs at opposite positions on each H_* or G opposite pair are negatives. Applying the equality twice shows each opposite pair in this all-changing cycle has full degrees differing by exactly one. Alternatively this is the adjacent-pair part of the degree-band theorem. In particular the H_* opposite pair in the all-changing cycle has two distinct degrees. The fixed H_* degree multiset has one site at one level and three at the other. Precisely one of the two H_* opposite pairs of any given pairing that realizes this requirement can contain that uniquely occurring degree; its complement consists of two sites of the same degree.

As a result, for a fixed restricted permutation U on Y, the assignment of its unique distinct-degree H_* opposite pair to G_0 or G_1 determines the type of omitted vertex: it must be F_0 if this H pair is in the G_0 cycle, and F_1 if in the G_1 cycle. **No restricted permutation can work for deletions from both types.**

For a fixed type F_i, the two possible omissions have opposite f signs. Their D-rows on Y are negatives of one another, with the same all-changing G_i cycle for any fixed restricted U. If that same U could realize both deletions, the degree equation on this cycle would hold with s_i and with -s_i on every site. Subtracting or adding yields d_i=d_{U i} for every site of the four-cycle. All four would then have equal full degree, contradicting the adjacent-degree pair conclusion. **No restricted permutation can work for both signs in one type.**

The ordinary deck hypothesis supplies one actual matched card isomorphism for each of the four omitted vertices of X. Thus their four restrictions to Y must all be distinct. Section 3 proves at most two exist. Contradiction.

There is no nonscalar F4 ambiguity. Together with scalar F4 reconstruction, this proves the stated full eight-type F4 branch theorem.

## 5. Audit, scope and attribution

This is a finite structural argument on the forced active support of an arbitrary-size graph, not a graph-order computation. A small direct exact local enumeration was useful during discovery, but the proof above does not depend on that computation or an unverified solver output. It uses only the cited reductions, binary edge equalities and the four actual omitted-card permutations.

Audit:
- Exchanging f,g and h,k preserves D, sends the relevant mixed sign pattern into the required opposite/equal form and preserves all preceding symmetric conclusions. Simultaneous negation is just coordinate representation; it does not modify either graph.
- The degree-band theorem's induction-free local count ensures the full G pair signs and H_* degree multiset. The four opposite-pair cycle constraint is for the actual isomorphism and forces an invariant Y even with arbitrary exterior.
- The two mixed sites have identical A adjacency to each G pair, while the two G signs have unequal A' adjacency to the mixed pair; forbidding their common opposite pair does not use exterior.
- Each permissible split H pairing is uniquely determined by opposite signed h evaluations. The two orientations on a fixed opposite-pair four-cycle yield genuinely different required unchanged edge values (both one vs both zero), so at most one succeeds for the same fixed A[Y],A'[Y].
- Four distinct restrictions are necessary, not assumed: the H_* one/three degree multiset and the actual all-changing degree equations distinguish type and sign of apex. Exterior permutations cannot alter this local-degree necessity.
- Scalar F4 is proved separately using midpoint invariance and integrality rather than scalar D^2. No missing scalar Gram assumption enters here.
- The conclusion covers the entire F4 maximal signed core at full walk corank four, including all multiplicities/exterior, but not F5 residual decoupled or proper smaller induced cores, rank-two ambiguity, larger walk corank or unrestricted Kelly–Ulam.

The signed classification is credited to [Stanić, accepted July 31, 2026, Figure 1 and Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). The spectral-frame and permutation-spectral routes are credited to [ProofAtlas's retained working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) with full argument inaccessible and general conjecture still open. Refreshed direct primary-source checking on Dec 28 found no accepted general resolution or exact prior F4 closure; this is bounded and priority remains uncertain. Written self-audited, no independent review or formalization. Keep as research pending the repository's publication gate.
