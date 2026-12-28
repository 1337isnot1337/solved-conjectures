# Cross-side permutation squaring excludes the six-cycle core

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Continues [CORANK-THREE-COUPLED-FINITE-CORE.md](CORANK-THREE-COUPLED-FINITE-CORE.md) and [COUPLED-CYCLE-CONSTANT-RELATIONS.md](COUPLED-CYCLE-CONSTANT-RELATIONS.md). Establishes a new cross-side adjacency equation that accommodates arbitrary involutive collar permutations. It excludes the actual six-cycle option on the six-site coupled side and gives exact collar-count and degree constraints in both remaining core sizes. No general reconstruction claim, independent review or formal verification.

## 1. Exact cross-side identity for any reverse card

Maintain the earlier hypotheses: distinct full response functions, ordinary walk corank three, one-sided coupled rank-two ambiguity. The disjoint cyclic spaces are L_p=span(p,w) and L_q=span(q); Delta=pq^T+qp^T is the adjacency difference, c is the nonzero internal coupling in A w=c p+d w. Let X=supp(p), X_*=supp(p) union supp(w), Z=X_* minus X, and Y=supp(q). Let z denote the indicator vector of Z in this note, not the spectral variable. The signed line Y has L+,L-,H+,H- at adjacent full degrees L,H=L+1. Put eta_j=0 for its low-degree sites and eta_j=1 for its high-degree sites; epsilon_j=1-2 eta_j. The earlier line reduction proves every Z site is adjacent exactly to the two high Y sites. For j in Y the old binary adjacency column into X_* is consequently

```math
r_j=\tfrac12\mathbf1_{X_*}-\tfrac12\epsilon_j z-\tfrac12 q_j p .
```

All vectors in this note that refer to a site set are restricted to that coordinate space as appropriate.

Fix an omitted i in Y and an actual old-to-new card isomorphism P. By the finite-core theorem, P preserves X_* and splits as the permutation U on X_* (all its non-involutory cycles) and an involution tau on the remaining survivors outside X_*. The only possible U cycles are one six-cycle or two three-cycles when |X_*|=6, and two four-cycles when |X_*|=8. No migrated exterior site is on those cycles.

For every site j outside X_* other than i, write r_j for its old adjacency column into X_*; set q_j=0 if j is outside Y. The new column is r'_j=r_j+q_j p. Genuine isomorphism and tau²=I give

```math
U r_j=r_{\tau(j)}+q_{\tau(j)}p,qquad
U^2 r_j=r_j+q_jp+q_{\tau(j)}U p.
```

Let S=U+U^T and J=U-U^T. Insert the explicit r_j for surviving j in Y, use U fixing ones, and multiply by U^(-1). The result is

```math
\boxed{-\epsilon_j J z=q_j S p+2q_{\tau(j)}p\qquad(j\in Y\setminus\{i\}).}
```

This equation is an exact binary adjacency constraint on the actual card isomorphism, not only a paired-spectral invariant. It uses three surviving signed-line sites and allows tau to map them to arbitrary exterior sites.

The four Y sites have both ratios q_j/epsilon_j=+1 and -1, each twice. Among the three survivors at least one of each ratio remains. Dividing the boxed identity by epsilon_j and subtracting it for two such survivors therefore forces **S p to be a scalar multiple of p**.

## 2. Exclude the single-six-cycle case

Suppose U is one six-cycle on X_*. Its nonreal real-coordinate space N has dimension four, split into two orthogonal rotation planes, on which S has eigenvalues +1 and -1. By the finite-core saturation proof L_p lies in N; the rank-two reflection Q_p negating L_p satisfies Q_p U Q_p=U^T on X_*, and therefore commutes with S. Hence L_p is S-invariant.

In fact L_p contains exactly one line from each rotation plane. The planes are distinct S-eigenspaces, so L_p splits between them. If a plane contained no part of L_p, then Q_p would be identity on that plane, contradicting Q_p U Q_p=U^T there because its rotation angle is neither zero nor pi. Thus each plane contributes one dimension.

By the cross-side identity S p is a scalar multiple of p, so p spans one of those two lines. The orthogonal w in L_p spans the other. But U is an actual automorphism of the unchanged induced adjacency A_{X_*}, so that symmetric adjacency commutes with U and S. It also preserves L_p by the original cyclic split. It must therefore preserve the distinct S-eigenlines in L_p, contradicting the nonzero c in

```math
A_{X_*}w=c p+d w.
```

This rules out every single-six-cycle reverse card. Consequently in the six-site case **every one of the four reverse deletions uses two three-cycles**, and the earlier two-triple coefficient dichotomy (c²=3/4 or 1 with exact coordinate patterns) is unconditional within that case. This argument does not require the full graph or the surrounding vertices to be small.

## 3. Exact matching and full degrees in the two-three-cycle branch

Now |X_*|=6 and U consists of two triples, each containing two opposite signed p sites and one Z site. Let N=range(J), the direct sum of their two sum-zero planes. Denote orthogonal projection onto N by a subscript N. Then S p=-p, J²=-3I on N, N contains p,w, and z_N is the nonzero projection of the two Z singleton indicators in their respective triples. In particular J z is nonzero.

The boxed identity in section 1 implies

```math
-Jz=l p,\qquad
l\epsilon_j=-q_j+2q_{\tau(j)} .
```

A surviving signed q is +/-1; its tau-partner's q is 0 or +/-1. Since both ratios q_j/epsilon_j occur among survivors, the only possible common values of l are +/-1: for q_j/epsilon_j=+1, l belongs to {-3,-1,1}, and for -1 it belongs to {-1,1,3}. In particular z_N=l J p/3 by applying J to the first relation.

If q_{tau(j)} is nonzero then its tau-partner is another surviving Y site (possibly itself). Write the same equation for both j and tau(j). Because |l|=1, the two q signs cannot be opposite (that would give magnitude three). They must be equal, and the equations force both epsilon signs equal and q_j/epsilon_j=l. There is only one Y site of any given pair of these signs, so tau(j)=j. If q_j/epsilon_j=-l the partner instead has q=0, i.e. it is a genuine exterior site outside X_* union Y. Thus all surviving Y sites are either fixed (ratio l) or transposed with exterior vertices (ratio -l), never transposed with a distinct Y site.

For each exterior vertex h with tau(h) outside Y, the square identity U² r_h=r_h shows its N projection is zero: U²-I is invertible on N. If h is paired to a surviving Y site j of ratio -l, then r_h=U r_j (since q_h=0), and

```math
(r_j)_N=-\tfrac12\epsilon_j z_N-\tfrac12 q_j p
= -\tfrac12\epsilon_j z_N+\tfrac12 l\epsilon_j p.
```

Using U=(J-I)/2 on N and z_N=l Jp/3 gives exactly

```math
(r_h)_N=\epsilon_j z_N.
```

All exterior vertices with nonzero N projection are precisely those partners, since z_N is nonzero. The full degree vector g restricted to X_* receives zero N projection from its internal adjacency (U is an automorphism, hence the internal degree vector is fixed by U). It also receives zero net N projection from the four full Y rows, since sum epsilon_j=sum q_j=0 over the full signed line Y. Thus

```math
g_N=z_N\sum_{j\in Y\setminus\{i\}:q_j/\epsilon_j=-l}\epsilon_j.
```

The indicated ratio group contains exactly one low and one high site in the full Y. If i is in the fixed group (ratio l), both partner-group sites survive and the sum is zero. If i is in the partner group, the sum equals -epsilon_i. Hence for each reverse deletion g_N is either zero or -epsilon_i z_N.

This last alternative can be made independent of the possibly changing triple partition. On each triple the projection onto the sum-zero plane subtracts the mean. The projection z_N has the value 2/3 at its sole Z site and -1/3 at each of its two p sites. If g_N=t z_N, the two p degrees on that triple are equal, and its Z degree is t plus their common degree. Define the full, deletion-independent difference

```math
D_g=\sum_{h\in Z}\deg(h)-\tfrac12\sum_{h\in X}\deg(h).
```

Then D_g=2t, since there are two triples. For an omitted low site it is in {0,-2}; for an omitted high site it is in {0,+2}. Both omissions are present in the ordinary deck, so D_g=0. For every reverse deletion this forces t=0, g_N=0.

We obtain the following more precise simultaneous conclusion:
- each triple in each reverse deletion has constant full degree, including its Z site;
- for every omitted i the common scalar l is q_i/epsilon_i, i belongs to the fixed-ratio group;
- exactly one surviving Y site of that same ratio is fixed, and the two survivors of the opposite ratio are both transposed to exterior vertices;
- the two exterior partner adjacency columns have N projections +z_N and -z_N respectively, and all other exterior columns have N projection zero.

These assertions hold simultaneously across all four actual reverse cards even if their triple partitions differ.

## 4. Exact collar count in the two-four-cycle branch

If |X_*|=8, the two four-cycles use all active sites and their nonreal space N consists of opposite-coordinate antisymmetric vectors on each cycle. On this space S=0, J²=-4I. The signed p and w have opposite-coordinate antisymmetry, so the indicator z of their r-only sites is constant on opposite pairs. Therefore Jz=0 and z_N=0. The boxed equation gives q_{tau(j)}=0 for every surviving Y site j. All three are transposed to distinct exterior sites outside X_* union Y.

For an exterior h not paired to surviving Y, U² r_h=r_h implies r_{h,N}=0. If paired to a j in Y, r_h=U r_j and r_{j,N}=-q_j p/2, so

```math
r_{h,N}=-\tfrac12 q_j U p.
```

These three nonzero projections are all the exterior coupling into N; all other exterior rows have zero N projection. As in section 3 the internal degree vector has zero N part and the sum of the four full Y columns has zero N part. The surviving Y signs sum to -q_i, so the full degree projection satisfies

```math
g_N=\tfrac12 q_i U p.
```

Equivalently (because the N projector is (I-U²)/2 on two quadruples),

```math
(I-U^2)g=q_i U p .
```

Thus the two opposite vertices in any actual four-cycle have full degree difference zero or +/-1, determined by the shifted signed p coordinates. No bound on the other exterior vertices or their induced subgraph has been made.

These new cross-side restrictions leave the two-three-cycle and two-four-cycle branches unresolved. They do not treat repeated full response columns.

## Prior art and self-audit

The [ProofAtlas August 2026 working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) describes the corank-three one-sided finite-core and arbitrary collar compatibility bridge as unresolved/audit-sensitive and credits earlier permutation and spectral rank bounds. The inaccessible retained proof prevents an exact priority comparison; no priority claim is made. Current primary reads [Zinchenko arXiv:2611.13728](https://arxiv.org/pdf/2611.13728) (two card types), [Searns arXiv:2611.32711](https://arxiv.org/pdf/2611.32711) (anchor-free trees), and the related [Zhu–Yue](https://arxiv.org/abs/2609.36895), [Farrugia](https://arxiv.org/abs/2612.33579) low-corank walk-matrix inversion papers do not establish the general reconstruction conjecture. The exact LeftToSolve statement remains open and the [Samuel Schlesinger formalization](https://github.com/SamuelSchlesinger/reconstruction-conjecture) retains its main conjecture as unproved. Other targeted repository and registry checks did not yield an accepted general resolution.

Audit: U is an actual permutation block on the entire unchanged induced X_* graph; tau is involutive on all other survivors by the previously proved core saturation, not an assumed preserved exterior labeling. The boxed equality follows by applying U twice with the correct old/new row change, and q at arbitrary exterior sites is defined zero. Both sign-degree ratios occur after any one deletion. In the six-cycle argument the distinct S planes each contain one negative-reflection direction because a rotation cannot be reversed by identity; A_{X_*} preserves L_p and commutes with S, so c nonzero is indeed contradicted. In the triple case J²=-3 on N, the two possible l signs follow from the exact discrete q partner values, and a nonzero q partner is necessarily the same degree/sign site by the paired equations. Exterior projections are computed by applying U to r_j; U=(J-I)/2 on N, with correct orientation. Full degrees sum all Y rows including the missing apex, whose terms in epsilon and q cancel; all exterior rows are present in each reverse card. The projection formula g_N=t z_N independently implies D_g=2t, so comparing low and high deletions does not require their triple partitions coincide. In the quadruple case z is fixed by U² by opposite-pair support, S p=0, and the exterior partner projections are nonzero because p is. The total full degree formula again includes all four q rows and exactly three exterior partners. These are direct self-audits, not independent review; general Kelly–Ulam remains open and the work stays on research.
