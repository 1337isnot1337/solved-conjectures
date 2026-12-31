# Recognition of equitable response classes with singletons and linear-cost separation

31 December 2026. Research continuation for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This improves the singleton separation cost of the previous [edge-local cycle result](EQUITABLE-PAIR-EDGE-LOCAL-CYCLE-MOMENTS.md) from a quadratic bound in the number of response pairs to a linear bound, using [the disjoint-layer separation theorem](SHORTEST-PINNED-PATH-LAYER-SEPARATION.md). It also supplies a missing ordinary-deck recognition theorem for equitable partitions with singleton classes, without a full quotient walk-rank assumption. All statements are arbitrary-order structural partials. General Kelly–Ulam remains open. Uses [Rutz's earlier pinned Section 2 weighted-count lemma](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex) with explicit credit.

## 1. A new mixed-class equitable recognition lemma

Let G have all full ones-resolvent response classes of size one or two, m pairs and s singletons, n=2m+s>=3 and r=m+s distinct response values. Suppose the response partition is equitable (A preserves the class-constant subspace S). Call a response class degree-isolated if it is the entire class of vertices having its degree. Let U be the set of degree-isolated response classes and b0=|U|. The same partition, full response, and degrees are intrinsic from the ordinary deck.

**Recognition theorem.** For any ordinary deck mate G' in the actual omission alignment, A' also preserves S and agrees with A on S if
- b0>=ceil(s/2); or
- b0=ceil(s/2)−1 and every degree-isolated response class is a singleton.

This notably covers s<=2 without any degree-isolation assumption for s=0 or with the second clause when s=1,2 and b0=0. It covers s=3 when there is a degree-isolated singleton and no other degree-isolated class, or b0>=2. It allows arbitrarily many singletons with the indicated degree-isolated landmarks.

**Proof.** Denote Delta=A'−A, and write x_i for the distinct response function on class i. Since actual cards are matched, their degree counts identify the number of neighbors of the omitted vertex with each full degree. Indeed if a_d counts degree-d vertices in the full graph, and u_d counts degree-d neighbors at an omitted vertex v, then its card has a_d−[deg(v)=d]−u_d+u_(d+1) vertices of degree d. Descending from the highest degree identifies every u_d. Therefore Delta annihilates every full degree-class indicator, and in particular 1_C for any C in U. This argument uses actual matching before any relabel.

Form the r-by-r class-aggregate symmetric matrix

    T_ij = 1_(C_i)^T Delta 1_(C_j).

For all a,b>=0 with a+b<n, (x^a)^T T x^b=0: positive exponents from the weighted edge lemma and zero exponents from Delta 1=0. Here powers are on r class nodes. Take the invertible matrix V_ia=x_i^a, a=0,...,r−1. The same inverse-Vandermonde formula as before (now starting with exponent zero rather than one) gives

    T_ij = w(i)w(j) R(x_i,x_j),  deg R<=2(r−1)−n = s−2,

for symmetric polynomial R over Q(t), where w(i) is the nonzero last-column dual weight. To check the degree: V^T T V has nonzero coefficients only when a+b>=n; the ratios of its inverse-transpose columns to the last column are polynomials of degree <=r−1−a. No division by x_i is needed for the zero-based Vandermonde, but the ratio formula is otherwise identical.

If s<2, R already zero. Otherwise T_ii=0 at each singleton class, by zero original diagonal. The s distinct roots of R(z,z), of degree<=s−2, force it identically zero and symmetry implies the factor (z−w)^2. For any C_i in U, both row and column of T vanish because Delta 1_(C_i)=0, hence R(x_i,w) and R(z,x_i) vanish at all r nodes and have degree<=s−2<r. Thus each of (z−x_i),(w−x_i) divides R. These linear factors are mutually relatively prime and are relatively prime to z−w, so their product and (z−w)^2 divide R. Their total degree is 2b0+2>s−2 under either of the stated hypotheses (when the second clause is feasible). Therefore R=0 and T=0. Equivalently the class-constant compression of Delta is zero: P_S Delta|S=0.

Since A preserves S by assumption, Delta x^a (full vertex coordinate powers) lies in S-perpendicular for every a. Weighted homomorphism counts of a two-leaf star with center power one and leaf powers a,a give, for a>=1, 2a+1<n,

    sum_v x_v (A' x^a)_v^2 = sum_v x_v (A x^a)_v^2.

The cross term in their difference vanishes since x*A x^a is constant in each class, whereas Delta x^a is class-balanced. For a sufficiently large real t all x_v>0, so equality forces Delta x^a=0. As the argument holds at every sufficiently large t with distinct responses, it is a rational identity. Also Delta 1=0. Hence Delta annihilates every full-coordinate power with exponent

    0<=a<=floor((n−2)/2)=m+floor((s−2)/2).

The number of these powers is m+floor(s/2)=r−ceil(s/2).

It remains to identify its action on all of S. For a paired class i choose a signed pair direction d_i (its two entries +1/−1 normalized). The row functional lambda_ij=d_i^T Delta 1_(C_j) annihilates those powers on the r distinct class nodes. It is zero for every C_j in U by the degree-class indicator property. It is also zero at its own class j=i: the within-pair symmetric zero-diagonal discrepancy has equal row sums on the two vertices. Under the first hypothesis there are at least ceil(s/2) zero coordinates from U. Under the second hypothesis its own class is not in U, so the trivial within-pair zero supplies one more, again at least ceil(s/2). Thus the functional has support at most r−ceil(s/2), no larger than the number of known consecutive vanishing moments. Vandermonde forces lambda identically zero. All signed pair directions span S-perpendicular; and the S-compression of Delta was already zero. Therefore Delta|S=0, proving recognition and equality of quotient action. This uses no full walk rank hypothesis.

The degree-isolation count is stated for the full graph (not the deleted cards); the proof reconstructs only the needed omissions' degree-neighbor counts. In particular both graphs being equitable is never assumed.

## 2. A linear-cost arbitrary support theorem at full quotient walk rank

Now assume the full walk span has dimension r (number of response classes). Then it equals S, which is therefore invariant, and the other mate agrees on S from its walk vectors. This is the stronger full-rank recognition already established, independent of degree-isolated classes. There are no nonzero mixed columns M. Consider the signed paired block F with arbitrary support H, and its counterpart F'. If any cycle sign product differs, let L be the shortest differing length. The previous triangle identity plus linear independence over Q of the r response functions (from full walk span rank) rules out L=3. For L>=4 let J be the union of changed shortest cycle edges, q=|V(J)|<=m, d=degeneracy(J), b=n−2q>=s.

By the layer lemma applied to the removed-edge paths of a particular changed L-cycle, the L−2 interior layers are disjoint. Let u be their union size, u<=q−2. Leave the largest layer unselected: its size is at least ceil(u/(L−2)). Select every other layer with the factor polynomial of its possible nodes, taking linear combinations of ordinary weighted cycle counts. As all other internal positions are fixed, the final layer sum is a constant-coefficient linear combination of distinct x_i times common nonzero factors, hence cannot vanish due to full walk rank. The needed ordered selector degree e satisfies

    e+1 <= u−L+4−ceil(u/(L−2))
         <= q−L+2−ceil((q−2)/(L−2)).

The second inequality follows since the integer-valued function u−ceil(u/(L−2)) is nondecreasing and u<=q−2. Write l=L−2>=2. Then

    e+1 <= q−l−ceil((q−2)/l)
         <= q−ceil(2 sqrt(q−2))

by AM–GM and integrality. For integer q>=4 the expression q−ceil(2 sqrt(q−2)) is nondecreasing: 2 sqrt(q−1)−2 sqrt(q−2)<1, so the ceiling increases by at most one per unit. Hence the single sufficient condition

    s >= max(0, m−ceil(2 sqrt(m−2)))     (m>=4)

guarantees e+1<=s<=b. The ordered edge-local moment theorem of the preceding file gives every ordered polynomial of degree <=b−1 zero, contradicting the selected one. For m<=3 all possible cycle lengths are at most three and no singleton inequality is needed.

Thus for all singleton/pair graphs at full quotient walk rank, **a linear singleton supply suffices for ordinary reconstruction for arbitrary signed matching support**, improving the earlier quadratic requirement floor((m−2)^2/4). This is a relation among structural class counts at all orders, not a finite verification.

An even simpler corank-free criterion not needing full rank applies to *any* class-balanced ordinary deck pair with disjoint mixed-column supports: if s>=max(0,m−2), then the pinned-first branch is excluded by the previous theorem. For the cycle-first branch, with q<=m and d<=q−1, b>=s>=d−1. The disjoint-layer cycle isolation degree <=q−L is within that theorem's ordered budget; all changed cycles excluded. In particular for a graph whose equitable response partition is recognized by §1, its mixed matrix is zero and this gives ordinary reconstruction with arbitrary matching support under s>=max(0,m−2), without full quotient rank.

## 3. Scope and audit

The degree-isolation lemma uses full degrees and actual matched cards, so does not assume a disguised class-labelled deck. The polynomial compresses only class sums and then proves zero; the subsequent weighted variance step needs original equitability and uses only exponent budgets strictly <n. The final row support count explicitly includes the within-pair zero, whose possible duplicate with a degree-isolated class is why the second clause requires singleton-only degree isolation. Full walk rank is used only in §2 for response-function linear independence and the recognized quotient, not as a consequence of §1. Ordered layer separation and the loss of one degree are as proved in the preceding file. At m<=3 no square-root expression is required.

Primary source and earlier prior-resolution scope as in the immediately preceding layer proof and the four-hour #156 record, including Rutz's 28 December exact TeX and no claim of distinct-only novelty. Bounded prior review, no priority certification, independent mathematical review or formal verification. General reconstruction of all singleton/pair graphs without the structural conditions, and larger response classes, remain open. Keep on research.