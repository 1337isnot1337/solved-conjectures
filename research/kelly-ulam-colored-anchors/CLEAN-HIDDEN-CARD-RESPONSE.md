# Clean hidden-card response tomography

**27 December 2026, research checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** A sufficient reconstruction criterion under the existing ordinary-deck boundary extraction, not a solution of general Kelly–Ulam. Self-audit only; no independent review, formal verification or priority claim.

## 1. Exactly what additional cards are used

Use the setup of [forward boundary extraction](FORWARD-EXTERIOR-BOUNDARY-TOMOGRAPHY.md) and [augmented transfer](LINE-GRAPH-BOUNDARY-COMPLETION.md). The graph has a bare 2-core B and rooted exterior forests; X is the set of nonempty forest sites, and Y is the set of empty sites. Require the preceding extraction hypotheses giving the full labeled X-block, the forest attached to each X site, and the augmented hidden transfer. Require additionally that the nonempty forest types themselves are pairwise distinct, so the X labels persist in clean hidden-vertex cards. More generally, any proved deck-intrinsic persistent labeling of X in these cards would suffice; it is not assumed that arbitrary repeated types can be labeled.

Write m=|Y|, A=A(B[Y]), N=A(B[X],B[Y]), W=[N;1_Y^T], and

```math
E(z)=(zI-A)^{-1},\qquad F(z)=WE(z)W^T.
```

The ordinary deck already determines F under the cited extraction hypotheses; all its entries are exact rational functions. Define a hidden deletion v to be clean if B-v still has minimum degree at least two (the empty core case is interpreted literally). Such a card has raw 2-core of order |B|-1 and the same nonempty forest inventory as G. Conversely these two observations identify exactly clean hidden deletions: an exterior deletion leaves the core order |B| unchanged; a core deletion with any secondary peeling has smaller raw core; a clean deletion at a nonempty site loses its positive-size rooted forest from the inventory attached to the surviving core. In this last case detached components are not counted as attached forests. Thus a clean hidden card can be recognized without knowing its omitted vertex or using an unprovided correspondence between different cards. The extra distinct-type hypothesis gives the actual X vertices in each such card. The other surviving core sites are the remaining hidden vertices.

For this particular card, compute the hidden adjacency A_{-v}, its incidence N_{-v} to the now labeled X sites, and W_{-v}=[N_{-v};1^T]. Their column ordering is immaterial to the invariant

```math
F^{(-v)}(z)=W_{-v}(zI-A_{-v})^{-1}W_{-v}^T.
```

Also compute the hidden card polynomial p_v(z)=det(zI-A_{-v}). These data are paired within one actual card, not independent multisets.

The full hidden polynomial p(z)=det(zI-A) is already determined: let P_ext be the product of the characteristic polynomials of all detached exterior forests, let H_X be the diagonal forest self-energy, and let K be the top-left X-by-X block of F. Two successive Schur complements give

```math
\phi_G=P_{\rm ext}\,p\,\det(zI_X-A_X-H_X-K).
```

All factors except p are known and the rational determinant has leading term z^{|X|}, so division is legitimate. The same formula is valid for empty exterior factors by taking their product as one.

## 2. Recover the complete hidden response column of the deleted site

For each recognized hidden clean card, cofactor expansion gives

```math
a_v(z)=E_{vv}(z)=p_v(z)/p(z).
```

The principal-deletion resolvent formula on the surviving coordinates, with zero extension on the omitted coordinate, is

```math
\widetilde E^{(-v)}
   =E-Ee_v e_v^TE/a_v.
```

It follows from the block inverse formula, or by multiplying its surviving block by zI-A_{-v}. Multiplication by W and W^T yields the rank-one identity

```math
D_v:=a_v(F-F^{(-v)})=b_v b_v^T,
\qquad b_v:=WE e_v.
```

The last entry of b_v is 1_Y^T E e_v=1/z+O(z^{-2}). Hence the last diagonal of D_v has a unique rational square root with leading term +1/z. Divide the last column of D_v by this square root to obtain the whole b_v. Existence is guaranteed by an actual graph; no numerical branch choice is used. The last entry is never identically zero.

In particular a deck-intrinsic **paired** data item (a_v,b_v) is known for every clean hidden deletion, with its multiplicity. Its Laurent coefficients give the adjacency column W e_v=[z^{-1}]b_v and every walk response W A^j e_v=[z^{-(j+1)}]b_v. This uses no full-rank assumption, does not assume the hidden incidence is uniquely determined by its Gram, and has no integer-lattice saturation hypothesis.

## 3. Clean deletion of every hidden site: a linear obstruction, not an arithmetic one

Suppose every hidden deletion is clean. This is certified by the number of recognized cards equaling m. For instance it holds if B has minimum degree at least three. Even if a competing reconstruction does not initially have a known minimum degree, the common recognized card count forces its every hidden deletion to be clean as well.

Assign a label to each occurrence of the data item in section 2. For each j>=0 the matrix

```math
B_j=WA^j
```

is now known with these columns in the same assigned order, using the coefficients of that occurrence's b_v. If distinct occurrences have identical responses, the choice of ordering is immaterial to these matrices. Any actual realization admits a bijection to the occurrences, including arbitrary orderings inside duplicate classes. Put

```math
C=\begin{bmatrix}B_0\\ B_1\\\vdots\\ B_{m-1}\end{bmatrix},
\qquad T=\begin{bmatrix}B_1\\ B_2\\\vdots\\ B_m\end{bmatrix}.
```

The unknown symmetric zero-diagonal adjacency A solves C A=T. The matrix N is already known as the original X rows of B_0.

**Full-span criterion.** If C has column rank m, a left inverse recovers A uniquely. Therefore the complete decorated graph is reconstructible under the stated clean-card and label hypotheses. It is unnecessary for the original incidence W itself to have full rank or for the integer Krylov lattice to have index one. This uses the extra individual hidden-deletion transfer data, not just F.

More generally let U=ker C have dimension k, and choose an m-by-k matrix Z whose columns are a rational basis of U. Denote its i-th row by z_i^T. Two symmetric solutions to C A=T differ by a symmetric matrix Delta with range in U, hence

```math
\Delta=Z H Z^T
```

for a symmetric k-by-k rational matrix H. For example, this follows using a left inverse L of Z and H=L Delta L^T because ZZ's orthogonal projector acts identically on both sides of Delta. Zero diagonals impose z_i^T H z_i=0 at every i.

**Diagonal rigidity criterion.** If the matrices z_i z_i^T span the vector space of symmetric k-by-k matrices, the only such H is zero by the nondegenerate trace pairing. Thus C A=T with zero diagonal again determines A uniquely, even with nonzero invisible dimension. This is a basis-independent, exact rank test. For k=1 it always holds, since a nonzero kernel vector has at least one nonzero coordinate. (The earlier, weaker corank-one Gram-only argument required full support because it knew W Delta W^T=0 rather than C Delta=0.) For k=2 three nonzero rows with pairwise distinct projective directions suffice: a nonzero homogeneous quadratic in two variables has at most two distinct projective zeros over the rationals. No claim that the criterion is automatic for larger k.

If the diagonal criterion fails, the remaining exact candidate space consists of symmetric H with those linear equations and with A_0+Z H Z^T binary off-diagonal, where A_0 is any particular symmetric zero-diagonal solution. The card diagonals, entire ordinary deck, and other known constraints may reject additional candidates. This is an obstruction description, not an assertion that nonzero H gives another graph with the same deck.

## 4. Only some clean hidden deletions: extend the identifiable boundary

If not every hidden deletion is clean, the Gram form of the Krylov space still determines whether any certified response b_v identifies an actual coordinate in that space.

Let g_{i,j}=A^j W^T e_i for original observation indices i and 0<=j<m. Derive their Gram matrix from the moments M_j=WA^j W^T=[z^{-(j+1)}]F: the (i,j),(i',j') entry is (M_{j+j'})_{i,i'}. Choose any independent subfamily q_1,...,q_r with invertible Gram H_0. The vector of inner products c=(q_i^T e_v)_i is known from the coefficients of the recognized card's b_v. Then the squared norm of the projection of e_v to the span is c^T H_0^{-1}c. Equality to one is equivalent to e_v belonging to that span since its actual norm is one. In particular this holds automatically if the span is the entire hidden space.

In the equality case q H_0^{-1}c represents the actual e_v in every compatible graph. All cross transfer entries between the q's are known from F using

```math
A^j E=z^j E-\sum_{h=0}^{j-1}z^{j-1-h}A^h
```

and the moments. Therefore all joint entries E_{uv}, W E e_v and known observations are determined for the recognized sites satisfying this projection test. Deduplicate by their exact Gram products. The synthetic unit forcing theorem in [SYNTHETIC-BOUNDARY-LATTICE.md](SYNTHETIC-BOUNDARY-LATTICE.md) can then start from these units together with any earlier detected synthetic units. If that set zero-forces A, it reconstructs the full N and A. Unlike the integral-lattice test, this permits rational coefficients certified by the actual card and norm-one projection, rather than claiming that arbitrary rational norm-one combinations are vertex indicators.

All of these conditions are sufficient, not necessary. If a clean card fails the projection test it still supplies its column b_v and diagonal a_v, but this argument does not identify its cross resolvent to other such cards. If hidden rank is deficient and the all-clean criterion fails, the general residual case is open.

## 5. Prior-art reconciliation and scope

A fresh search on 27 December found particularly close earlier work: Zhipeng Lu, [Integral saturation of adjacency-degree lattices, arXiv:2611.01838v1](https://arxiv.org/html/2611.01838v1), 1 November 2026. Theorem S5.4 classifies the full AD principal moment fibre by graph-admissible unimodular overlattices; S6.5 gives the four-site Godsil–McKay alternative at index two. Appendix S7 explicitly identifies the multi-boundary extension as a further direction. Thus neither lattice saturation nor the index-two mechanism should be represented as an original discovery in isolation. The AD moments in that paper include multiplication by the degree diagonal; the boundary transfer here is a different data source, and the additional clean-hidden-deletion transfer columns above are not inferred merely from an AD or Krylov Gram.

Other earlier sources read directly: [Wang, arXiv:1410.2164v3](https://arxiv.org/pdf/1410.2164), Theorems 1.1 and 2.1, arithmetic walk-matrix criteria and regular orthogonal similarities; [Wang–Luo–Wang, arXiv:2602.14213v1](https://arxiv.org/pdf/2602.14213), Theorem 5 for odd-prime level bounds under a rank hypothesis; [Abiad–Haemers, EJC 19(3) 2012 P13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p13/pdf/), section 2 for classical four-vertex switching; [Wang–Wen–Guo, EJC 32(4) 2025 P4.33](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), Theorems 3 and 5 for rooted generalized cospectrality and reconstructibility; [Burgarth, arXiv:1709.02932](https://arxiv.org/pdf/1709.02932), boundary forcing reconstruction. Their overlap is acknowledged. The Schur identity and rank/Gram linear algebra are standard. The present step concerns their use with identifiable clean hidden cards and the separate ordinary-deck extraction. No exhaustive priority determination is claimed. [Zinchenko, arXiv:2611.13728v1](https://arxiv.org/html/2611.13728v1), Theorem 1.1 concerns only two distinct card types, not the general conjecture.

Audit: require identity of persistent labels between each selected ordinary card and the full F's X rows; no such identity is assumed merely from a repeated type. The card counts distinguish clean hidden deletions from exterior and occupied-site deletion. The characteristic factorization uses identical full exterior factors, never deletes an exterior vertex to calculate p_v. Each response is a whole vector from one card; no independent component matching. The canonical square-root sign comes from the all-ones observation. Duplicate column labels are allowed and preserve the common equations. The difference of two symmetric solutions has both column and row space in ker C, stronger than vanishing only after a double compression. The projection certificate is exact and uses the known norm of the deleted coordinate. No independent reviewer or Lean check; keep on research, not main.
