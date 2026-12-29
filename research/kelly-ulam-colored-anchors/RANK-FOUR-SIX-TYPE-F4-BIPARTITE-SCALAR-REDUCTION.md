# All odd-multiplicity scalar patterns in the six-type F4 core 6g reconstruct

29 December 2026. Restricted theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the six-type F4 core 6g at ordinary walk corank four and full-rank discrepancy, the two-shore reflection alternative has even size on every type, and all scalar-pencil cases reconstruct except possibly the one pattern where all six type sizes are two. In particular, the latter is the only scalar case left, with twelve active vertices and arbitrary unchanged exterior. The nonscalar even reflection branch remains open. Self-audited, no independent review, formal verification or priority claim.

## 1. Setup

Use [the 6g bipartite-pencil theorem](RANK-FOUR-SIX-TYPE-F4-BIPARTITE-PENCIL.md) with row types g,k,h,h+g,f,f+k. Let L=span(f,k), R=span(h,g) be the two perpendicular invisible planes with disjoint site supports. Put D=A'-A=f odot h-f odot g+k odot g and F=(A+A')/2. The restriction of D to K=L+R is invertible. Write x,y,e for the type sizes pure f,pure k,f+k and z,w,j for pure g,pure h,h+g.

The preceding block lemma gives either F preserving both shores (reflection) or, in orthonormal singular-vector coordinates,

    D=[0 sI; sI 0],  F=[r_L I gamma J; -gamma J r_R I],
    s>0, gamma!=0, J=[0 -1; 1 0].

In the second case T=D/p is a scalar quadratic pencil, D²=s²I on K, and (x,y,e) is proportional to (j,w,z). In every scalar-pencil case (with or without reflection), the only possible shore size triples are (1,1,1), (2,2,2), or a permutation of (3,1,1).

## 2. Reflection requires every type size even

For any site v of the opposite shore, the exact row D_v on the left is supported on two of its three types and vanishes on the remaining type X. All entries of F_v on the two changed types equal 1/2. Every vector of L is perpendicular to ones, so for u in L,

    (F u)_v = sum_{i in X} (F_vi-1/2) u_i.

The entries F_vi on X are binary because D_vi=0. Pick u in L with nonzero evaluation on X; on that type its entries are a fixed nonzero real scalar times the actual signs of the type. In the reflection branch F preserves L, so (Fu)_v=0 since v lies outside the support of L. Dividing by that nonzero scalar, the last sum is a sum of |X| numbers in {−1/2,+1/2} and equals zero. Thus |X| is even. Each left type is untouched by one of the three nonempty opposite types (their exact rows are k-f, f, k), so each has even size. The reverse shore argument gives the same result for every right type, using rows h-g, g, h. This proof uses the actual binary midpoint entries, not merely the zero-resolvent diagonal.

It follows that a scalar reflection can only have both triples (2,2,2), and that every nonscalar reflection has even sizes and no repeated full walk responses.

## 3. A singleton shore in the non-reflection case gives a literal three-cycle

Suppose one shore consists of exactly three sites, one in each type; call it the left shore (interchange shore names in the orthonormal block lemma if necessary). By balance and dimension its invisible plane L is precisely the zero-sum subspace of those three coordinates. Section 2 excludes the reflection branch, so take the non-reflection block form of section 1.

Fix any active v on the opposite shore. The vector d=D e_v lies on the three left sites with exactly two nonzero entries, one +1 and one −1. Thus ||d||²=2. The projection m of F e_v onto L is the zero-sum part of the three left midpoint entries, two of which are 1/2 and the third is either 0 or 1. Hence ||m||²=1/6. These are exact statements in the full graph coordinates; no assumptions on exterior rows or adjacencies. From the cross-block form in section 1, in the orthonormal coordinates m=(gamma/s)Jd. Thus gamma²/s²=1/12.

The two adjacency cross blocks from R to L are

    B_+=gamma J+(s/2)I,
    B_-=gamma J-(s/2)I.

They are invertible and have equal singular scalar. The orthogonal map U=B_+ B_-^(-1) on L is a rotation of angle plus or minus 120 degrees: its cosine is

    (gamma²-s²/4)/(gamma²+s²/4)=-1/2,

and determinant is positive. Every such rotation on the Euclidean zero-sum plane of a three-site coordinate set is one of the two literal cyclic permutations of those sites restricted to the plane. This is immediate from their eigenvalues exp(±2 pi i/3) and the two possible orientations of a planar rotation.

Extend U by identity on R and K-perpendicular. It is exactly that literal three-cycle on graph vertices, because it fixes the constant vector of the three-site set and all other coordinate rows. It conjugates A to A': on L the midpoint diagonal block r_L I is unchanged; on R the diagonal block is unchanged; the cross equation is U B_-=B_+; and on K-perpendicular both parents coincide. Thus every non-reflection branch with a singleton shore reconstructs, without needing any information about the other shore's size. This covers all uniform scalar pairs involving a (1,1,1) triple.

## 4. The nonuniform scalar patterns give a product of two transpositions

Now consider the non-reflection branch whose proportional size triples are not uniform. By the preceding scalar size theorem both exact triples have one size three and two sizes one, with

    (x,y,e)=(j,w,z).

Each shore consequently has a two-site signed direction in its invisible plane, consisting of two opposite entries because it is perpendicular to ones. Let u be the direction on L and v on R. The following table gives them explicitly according to the unique large left type, with the corresponding right type large by the displayed size matching:

| Large left type | Large right type | u on L | v on R | Dv |
|---|---|---|---|---|
| pure f (x=3) | h+g (j=3) | k | h-g | 2f-k |
| pure k (y=3) | pure h (w=3) | f | g | -f+2k |
| f+k (e=3) | pure g (z=3) | f-k | h | f+k |

Every indicated u,v has support exactly two sites, with entries ±1. To check the final column, use Dv=f((h-g)^T v)+k(g^T v) for v in R and the actual Gram products h·g=j, f·k=e, ||h||²=w+j, ||g||²=z+j. In every row ⟨u,Dv⟩=0: in the first case ⟨k,2f-k⟩=2e-(y+e)=0; in the second ⟨f,-f+2k⟩=-(x+e)+2e=0; in the third ⟨f-k,f+k⟩=x-y=0. No assumption on unsigned sign arrangements enters these products.

Let U_L and U_R negate u and v in L and R respectively and fix their perpendicular lines. Extended by identity off their supports, they are exactly the two literal transpositions of the indicated opposite-sign pairs. Since D maps R onto L as a positive scalar times an isometry (D²=s²I), it transports the reflection U_R into the reflection negating Dv in L, which is the line perpendicular to u. Consequently, writing D_LR for the cross block from R to L,

    U_L D_LR U_R = -D_LR.

In the chosen orthonormal singular-vector coordinates of section 1, the midpoint cross block is C=(gamma/s)J D_LR. A two-dimensional orthogonal reflection anticommutes with the 90-degree rotation J. Therefore

    U_L C U_R
      = -(gamma/s) J U_L D_LR U_R
      = C.

The midpoint within-shore blocks are scalar and commute with both reflections. The product U of the two disjoint literal transpositions acts as these reflections on K and as identity on K-perpendicular. Thus U preserves F and reverses D, and U A U^T=A'. This gives graph isomorphism for all three positions of the size-three type, regardless of exterior or actual signs.

## 5. Remaining scope

The preceding theorem forced only the uniform or matched nonuniform triples in the non-reflection scalar branch. Sections 3–4 reconstruct all of them except (2,2,2) on each shore. Section 2 independently reduces every scalar reflection to the very same all-two pattern. Thus all possible scalar branches remaining have exactly six signed projective types of multiplicity two, twelve active vertices, and arbitrary exterior. In the nonscalar branch the midpoint is a reflection and all six type sizes are even, with the earlier per-shore upper bound twenty-four. No ordinary-deck reconstruction is yet claimed for those residual branches.

Audit: the parity proof uses zero F projection in the reflection case and binary entries on the untouched third type, not an unjustified separation of rational weighted sums. The three-cycle uses the exact zero-sum plane of three singletons, so it really is a vertex permutation fixing all of K-perpendicular; a rotation on a six-site shore would not automatically have that property. In the nonuniform scalar case the product of two transpositions is literal because each direction is an actual balanced two-site signed column. The scalar D² condition is used only in the non-reflection branch where it was derived by the quadratic and cubic moment equations. This verifies both within-shore and cross blocks and the arbitrary exterior action.

Attribution: [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a) supplies the core; [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records earlier low-corank spectral routes whose retained full argument is unavailable. New direct searches on Dec 29 found [Luo–Hu 2610.14135](https://arxiv.org/abs/2610.14135) concerns two-token graphs, [Stanić's regular bipartite signed spectral characterization](https://doi.org/10.1016/j.dam.2026.06.010) concerns signed spectra, and [switching reconstruction 2611.13901](https://arxiv.org/abs/2611.13901) concerns a switching deck, not this ordinary vertex-deck restriction. No exact prior theorem or accepted general solution located in the bounded ongoing review. No priority guarantee or independent review. General corank four and Kelly–Ulam remain open; keep on research.
