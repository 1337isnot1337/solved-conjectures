# The remaining 6h branch has two canonical nonscalar cores

30 December 2026. Restricted ordinary-deck structural result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The [6h decoupled support theorem](RANK-FOUR-SIX-TYPE-F4-6H-DECOUPLED-SUPPORT.md) left precisely two unsigned size profiles with ten or twelve active sites. Exact enumeration of the forced signed core and the actual mixed-omission permutation constraints excludes every ten-site profile and every scalar profile. Of the remaining twelve-site nonscalar profiles, only eight old/new core pairs survive the necessary mixed-card column-count conditions; up to signed-core relabeling, simultaneous complementation and exchanging parents, all are represented by two explicit cores. Their invisible adjacency planes have polynomials Z²−2Z−4 and Z²+2Z−4. Arbitrary unchanged exterior remains unbounded. This is a structural reduction, not full 6h or general reconstruction. Self-audited only, no independent review or priority claim.

## 1. Exact finite catalogue of the forced core

Use the ordered six row types g,h-k,h+g,h+k,f,f+k, with sizes (2,m,2,m,2,2) and m in {1,2}. The preceding theorem showed all remaining scalar or nonscalar pairs have common walk-invisible space K spanned by the four signed columns, discrepancy

    D=f odot h-f odot g+k odot g
      = f odot h_0+k_0 odot g,

where h_0=h-g/2,k_0=k-f/2. The directions f,g,h_0,k_0 are mutually perpendicular and the adjacency midpoint F preserves every one of their lines. In particular the two planes span(f,h_0),span(g,k_0) each preserve A and A'.

Every active type consists of a number of positive rows and the remaining negative rows. Enumerate the number of positives in each type from zero to its size, imposing that all four signed columns annihilate ones. Within each type order positive rows first, then negative; every sign configuration is represented up to within-type relabeling. A simultaneous negation of all signed columns has no effect on the discrepancy; quotient this redundant sign profile by choosing one of the corresponding two count tuples.

Let X be the integer row matrix whose four columns are f,g,2h_0,2k_0, i.e. f,g,2h-g,2k-f. Its rows vanish at all exterior sites. On the active core let C denote the full old induced adjacency, with zero diagonal. The discrepancy entries between all core rows are determined from the signed F4 bilinear form. Every changed entry of C is forced by (1-D_ij)/2, and every unchanged off-diagonal entry is an arbitrary binary bit subject to symmetry. Write M=2C+D for the doubled midpoint on this core. The four preserved directions imply

    M X = X diag(P_f,P_g,P_h,P_k),

where each P is twice the applicable midpoint eigenvalue. Because the exterior X rows vanish, these are necessary equations just on the finite core. In fact each P is an integer: every X column has a nonzero entry of magnitude one at some active row (pure f or g, or the half-shifted other leaf types for 2h_0,2k_0); the left side there is an integer. No numerical bound on P is needed.

The [standalone certificate](sixh-decoupled-core-check.js) enumerates all such core adjacencies by exact row backtracking. At each row enumerate the binary entries at its unchanged off-diagonal positions, with all changed entries and the zero loop fixed. The resulting row of M X must vanish wherever the row of X vanishes; each other coordinate gives an exact value of the corresponding P. Keep only integer values and their row assignments. Join the row choices by consistency of their fixed symmetric edge bits and of all common diagonal P values. This enumerates all necessary core midpoint profiles; the unknown exterior imposes no additional assumed restrictions. The catalogue has:

| m | Signed count profiles up to overall negation | Core adjacency profiles | Distinct P tuples |
|---:|---:|---:|---:|
| 1 | 2 | 144 | 8 |
| 2 | 3 | 576 | 16 |

For each profile set (alpha,beta,gamma,delta)=P/2 in the f,g,h_0,k_0 directions respectively. The common old invisible characteristic factor on the f/h_0 plane is

    p(Z)=Z²-(alpha+gamma)Z+alpha gamma-(2m+1),

and on the g/k_0 plane

    q(Z)=Z²-(beta+delta)Z+beta delta-(2m+1).

This follows directly from the cross block -D/2 and the norm squares ||f||²=||g||²=4, ||h_0||²=||k_0||²=2m+1. Split scalar p=q from nonscalar p!=q. The catalogue is an overcount of possible parents, not a claim that all listed cores extend to graphs with equal ordinary decks.

## 2. Actual mixed-card permutations on the eight-site union

For any actual omitted h-k or h+k vertex, all eight sites in supp(f) union supp(g) change. Their full walk responses are distinct by the support theorem (no f or g support has size two now, and no other repeated pair is allowed). All invisible roots are visible at that omitted site, as shown in that theorem for both decoupled cases. The regular reflection negating L=span(f,g) fixes the site, and the commuting card residual of an actual matched permutation is symmetric. At least eight changed sites must lie in non-involutory cycles; the skew rank bound is four. Thus it is attained, and the non-involutory cycles are exactly two four-cycles supported on this eight-site union. Their skew range contains L by saturation. Every other survivor moves only by an involution.

Reorder each four-site signed support into signs s=(1,1,-1,-1). On the union take f=(s,0),g=(0,s), and let Q be the regular reflection negating these two lines. Its integer doubled matrix is 2Q=2I-ff^T-gg^T. The local actual permutation P on the union must obey all of:

- Its cycle type is two four-cycles.
- P² f=-f and P² g=-g, since both lie in the quarter-turn skew range.
- QP is symmetric, as the local block of the symmetric residual.
- It conjugates the old eight-site induced adjacency to the new one, comparing the known C and C+D blocks.

In the scalar case there is additionally the signed-cycle restriction: each entire support of f and of g comprises its own actual cycle, as proved earlier by the scalar rational row and vanishing on h±k. The nonscalar case does not assume this; intermixing the two supports is allowed.

The certificate enumerates all 8! permutations of these coordinates and tests the first three exact constraints; it obtains 32 actions, of which 16 separate the two supports. It then tests the actual old/new induced adjacency equality in the particular core. The corrected use of the doubled integer matrix handles the reflection without floating point.

## 3. Count equations impose simultaneous feasibility across every mixed omission

Every column into the eight-site union from a vertex outside it belongs to the binary alphabet on which Q maps binary vectors to binary vectors. The alphabet is generated by all 2^8 binary columns and testing 2Q c entrywise. A column is active if Qc differs from c, neutral otherwise. The four or two mixed-type columns from core vertices are active; every unchanged exterior column is neutral, because the discrepancy vanishes there and Q conjugates the full parents. Their counts are full vertex counts, not bounded by this finite core enumeration.

For each retained P let b=QP. The reflected residual is a symmetric involution here, and the code verifies b permutes the entire binary alphabet involutively. At every mixed omitted site with old column c, the outside actual involution must transport old survivor columns by b. Thus the multiplicity vector satisfies

    n_i - n_(b i) = 1_(i=c)-1_(b i=c).

All active counts are fixed by the actual mixed-type columns, including any repetition. Neutral counts are unrestricted nonnegative integers. For each mixed omitted site choose a retained P and impose all its equations simultaneously on the same full count vector. Exact feasibility is checked by weighted union-find using relative integer potentials; an added fixed-zero vertex imposes active counts. A component containing the fixed zero must have all counts nonnegative; every other component can be shifted upward by an arbitrary integer, so no exterior-size bound is introduced. The code also verifies the corresponding target degree equations d_(P i)-d_i=(Qc)_(P i)-c_i, and the necessary equal unordered degree pairs across the two sign pairs on each support, since f,g annihilate each full-degree indicator. This additional degree test leaves the final counts unchanged.

The exact results are:

| m | Pencil regime | Core profiles | Local card action exists | Simultaneous count test | Also degree test |
|---:|---|---:|---:|---:|---:|
| 1 | nonscalar | 80 | 0 | 0 | 0 |
| 1 | scalar | 64 | 0 | 0 | 0 |
| 2 | scalar | 240 | 32 | 0 | 0 |
| 2 | nonscalar | 336 | 40 | 8 | 8 |

Thus all ten-active-site and all scalar cases of 6h are impossible. Only eight balanced twelve-active-site nonscalar core pairs remain, with two sites of each sign type (one plus and one minus within each of the six projective types). The certificate's counts are exact integer assertions and were run directly. The filters ignore possible further restrictions from the outside permutation and arbitrary exterior edges, so failure of these necessary conditions is sound regardless of exterior.

## 4. Two canonical remaining signed-core pairs

For the eight surviving exact core profiles, the certificate checks relabeling equivalence to two representatives. It enumerates all pair-preserving relabelings of the six size-two types (permutations of the six pairs, and independent exchanges within each pair), simultaneous graph complementation, and exchanging the two parent graphs. For each comparison it tests every entry of the old core adjacency and signed discrepancy after the proposed transformations. Complementation takes C to J-I-C and D to -D; parent exchange takes C to C+D and D to -D. All eight have a checked witness to one of the two representatives below. These operations on the whole graph preserve equal ordinary decks and nonisomorphism, and relabeling the finite core extends over arbitrary exterior, so this is a reduction to at most two canonical core patterns, not a claim on total parent order.

Number the sites 0 through 11 by the ordered types (g,h-k,h+g,h+k,f,f+k), with + then - at each type. The first representative has old core edges

    0-2, 0-5, 0-7, 0-8,
    1-3, 1-4, 1-6, 1-9,
    2-4, 2-6, 2-9, 2-11,
    3-5, 3-7, 3-8, 3-10,
    4-7, 4-11, 5-6, 5-10,
    6-9, 6-11, 7-8, 7-10, 8-10, 9-11.

The second is the first with the eight additional unchanged edges

    0-10,0-11,1-10,1-11,4-8,4-9,5-8,5-9.

The discrepancy is in both cases D=f odot h-f odot g+k odot g with the displayed sign ordering. The canonical doubled midpoint values are P=(2,-2,2,-2) in the column order f,g,2h_0,2k_0. Thus m=2 and the canonical invisible-plane quadratics are p(Z)=Z²-2Z-4 and q(Z)=Z²+2Z-4. Both are distinct irreducible quadratics. The code outputs the two full matrices and relabeling witnesses. Neither displayed finite-core graph pair is claimed to have equal decks, and the full exterior remains arbitrary.

## 5. Scope and audit

All conditions are necessary for the forced finite active core of any arbitrary-order counterexample. The exact row enumeration imposes signed column balance and midpoint eigenline equations without a graph-order or exterior cardinality bound. The mixed local actions are actual permutations on the whole eight-site non-involutory union, whose invariance follows from skew saturation before the test. Nonscalar actions may intermix supports. The multiplicity feasible set permits every neutral count to be arbitrarily large when not fixed by the equations, and the retained actions are selected jointly for every omitted mixed vertex, using a single fixed core adjacency. The canonical normalization explicitly verifies C and D, not just spectra or unsigned support isomorphism.

The remaining 6h task is to close the two canonical nonscalar configurations with arbitrary exterior, possibly using other ordinary-card omissions. No full 6h, full corank-four or general reconstruction claim follows. Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/) and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) advertises distinct full walk sequences, and these two remaining configurations have distinct full responses; potential overlap is explicit, full source inaccessible and validity/priority undetermined. No exact prior mixed-card profile reduction found in bounded review. Self-audited, no independent review or formal verification; retain on research.