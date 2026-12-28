# A one-dimensional quadratic ambiguity pencil forces two eigenvalues

28 December 2026. Structural partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The full conjecture remains open. This result applies in arbitrary walk corank when the difference has full rank on the invisible space and the space of diagonal-zero symmetric forms there has dimension one. It gives a new reduction and, in corank four, a sharp card multiplicity constraint. Self-audited only; no independent review, formal verification or priority claim.

## 1. Setup and theorem

Let G,H be simple graphs with equal ordinary vertex-deleted decks. Align their deleted card occurrences, write A,A' for the aligned adjacencies, and let K be the common orthogonal complement of the full all-ones walk space M. The standard [ordinary-deck extraction](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md), section 1, establishes that A,A' preserve K, agree on M, are cospectral, and have equal matched diagonal resolvents. Put D=A'-A, assume D is nonzero, and assume the restriction of D to K is invertible.

For x_i=P_K e_i, define the real linear space

```math
\mathcal C=\{C\in\operatorname{Sym}(K):\langle x_i,Cx_i\rangle=0\text{ for all }i\}.
```

The hypothesis is dim C=1. Since D has zero diagonal, this means C=span(D|K). We prove:

1. There exist t in R and rho>0 with (A|K-tI)^2=(A'|K-tI)^2=rho I. Both have precisely the two eigenvalues mu_+=t+sqrt(rho) and mu_-=t-sqrt(rho), each with multiplicity dim(K)/2. In particular dim K is even.
2. For every omitted vertex v where x_v is nonzero, the invisible eigenspace of its card at either mu_+ or mu_- has dimension exactly dim(K)/2-1. Every other invisible card eigenspace has dimension at most one. Here an invisible eigenspace means the intersection of a card eigenspace and that card's all-ones walk complement, not its full eigenspace.
3. If dim K=4 and x_v is nonzero, there is an orthogonal conjugator Q from A to A' fixing e_v and 1, with rank(Q-I)<=2. Every actual old-to-new isomorphism permutation P of the matched v-deleted cards then satisfies rank(P-P^T)<=4. This conclusion does not require distinct full walk rows.

## 2. The resolvent inverse identity

All matrices in this section are restricted to K. Write E(z)=(zI-A)^(-1), E'(z)=(zI-A')^(-1). Since the full operators agree on M, the difference of their full resolvents is supported on K and agrees with E'-E there. Equality of all matched full resolvent diagonals shows E'-E belongs to the rational extension of C. Indeed the coordinate conditions are constant real linear equations; a real basis of their kernel extends to a basis over the rational function field. Hence

```math
E'-E=h(z)D.
```

The Laurent expansion gives h(z)=z^(-2)+O(z^(-3)), so h is nonzero. The resolvent identity E'-E=E'DE permits inversion over real rational functions, using D invertible:

```math
h(z)^{-1}D^{-1}=(zI-A)D^{-1}(zI-A')
=z^2 D^{-1}-z(AD^{-1}+D^{-1}A')+AD^{-1}A'.
```

Since at least one entry of D^{-1} is nonzero, h^(-1) is a monic quadratic polynomial. Write it z²-2tz+c with real coefficients. Let F=(A+A')/2 and M_0=F-tI. Comparing the linear coefficients and cancelling the opposite D/2 terms gives

```math
FD^{-1}+D^{-1}F=2tD^{-1},
\qquad M_0D^{-1}+D^{-1}M_0=0.
```

Thus M_0 D + D M_0=0 as well. Comparing constants,

```math
cD^{-1}=AD^{-1}A'=FD^{-1}F-D/4
=(t^2I-M_0^2-D^2/4)D^{-1}.
```

Therefore M_0²+D²/4=(t²-c)I=rho I. Since M_0 is symmetric and D is symmetric invertible, rho is strictly positive. Now A-tI=M_0-D/2 and A'-tI=M_0+D/2. The mixed terms vanish on squaring by anticommutation, giving both claimed quadratic identities. Both eigenvalues must occur in each restriction: if A|K were a scalar, cospectrality and symmetry would force A'|K to be the same scalar, contradicting D nonzero.

Let U,U' be the two mu_+ eigenspaces and P_U,P_U' their orthogonal projectors. They have equal dimension m by the full spectrum and agreement on M. Since D=(mu_+-mu_-)(P_U'-P_U), invertibility implies U intersect U'={0} and U^perp intersect (U')^perp={0}. The dimension formula then forces 2m<=dim K and 2(dim K-m)<=dim K, i.e. m=dim K/2. This proves claim 1.

## 3. Invisible card eigenvalues at an active site

Fix v with x=x_v=P_K e_v nonzero. The diagonal of D is zero, so the norms of P_U x and P_U' x are equal; the analogous equality holds for the minus eigenspaces by orthogonality. Neither projection of x into either A|K eigenspace can vanish: if one vanished, the corresponding primed projection would vanish as well, so x would be an eigenvector with the other eigenvalue for both A and A', contradicting D invertible. In particular there is a full invisible eigenvector at each mu_+,mu_- with a nonzero v coordinate.

Write A_0 for the v-deleted card. If h is an invisible card eigenvector at mu, extend it by zero at v to a vector h_bar. The card eigenvector equation says

```math
(A-\mu I)\bar h=\gamma e_v
```

for the single apex-neighbor scalar gamma. Also h_bar is orthogonal to full ones. At mu=mu_+ or mu_-, dot with a full invisible eigenvector at mu whose v coordinate is nonzero. Symmetry gives gamma=0. Thus every such h_bar is a full eigenvector orthogonal to ones, hence lies in K. Conversely every full invisible eigenvector at mu vanishing at v restricts to a card invisible eigenvector (its card eigen-equation and orthogonality to card ones suffice). The full eigenspace in K has dimension m and evaluation at v is nonzero on it; its zero-evaluation subspace has dimension m-1. This proves the exact dimension for each of these card eigenvalues.

For any mu other than mu_+,mu_-, a card invisible eigenspace of dimension at least two would contain a nonzero h with gamma=0, since gamma is a single linear constraint. Its extension would then be a full invisible eigenvector at mu, impossible by claim 1. All remaining invisible card eigenspaces have dimension at most one. This proves claim 2, including equality cases where a full main eigenvalue equals one of the two invisible eigenvalues.

## 4. A rank-two card conjugator in corank four

Now dim K=4, so both full invisible eigenspaces have dimension two. The equal projection norms established above allow an orthogonal map Q_K taking the two eigenspaces of A onto the corresponding ones of A', separately taking each projection of x to the corresponding primed projection. It fixes their sum x. Extend Q_K by identity on M to obtain Q with Q A Q^T=A' and Q e_v=e_v, Q1=1.

We can choose det Q_K=+1. If an initial choice has determinant -1, compose on the left with the reflection in a one-dimensional line in the two-dimensional mu_+ eigenspace of A' orthogonal to its nonzero projection of x. That reflection commutes with A', fixes x, and reverses the determinant, so preserves every other requirement. Since Q_K fixes nonzero x, its restriction to x^perp in K is a real orientation-preserving orthogonal three-by-three matrix. It has a +1 eigenvalue (nonreal eigenvalues form conjugate pairs and determinant is +1). Thus Q_K fixes at least two dimensions of K and rank(Q-I)<=2. No assertion that Q itself is symmetric is necessary.

Because Q fixes e_v, its survivor block Q_0 conjugates the two matched cards and fixes their ones vector. Let P be any actual permutation with P A_0 P^T=A'_0, supplied by ordinary deck equality. Then R=Q_0^T P commutes with A_0, is orthogonal and fixes its ones vector, hence its entire walk space. By claim 2 each nonempty invisible eigenspace is one-dimensional. Thus R acts as an independent sign on each and is symmetric. Since P=Q_0 R,

```math
P-P^T=(Q_0-I)R-R(Q_0^T-I),
\qquad\operatorname{rank}(P-P^T)\le 2\operatorname{rank}(Q_0-I)\le4.
```

Consequently P has at most two conjugate pairs of nonreal eigenvalues, counted with multiplicity; a permutation cycle of length ell contributes floor((ell-1)/2) such pairs. This bound applies to actual matched card isomorphisms, not to arbitrary pairings of local profile multisets. It proves claim 3.

## 5. Source boundary and audit

The [ProofAtlas graph reconstruction research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (source recorded August 2026, checked today) proposes the quadratic-frame approach, low-corank spectral reductions, repeated-spectrum card permutation bounds, and a higher-rank ambiguity task. We credit those routes, not claim their novelty. Its full retained argument is unavailable. Our statement is the exact one-dimensional-frame and full-rank consequence above, with an explicit proof of the two-eigenvalue and card multiplicity assertions. Targeted primary-source searches for reconstruction via non-main two-eigenvalue spectra and rank-four adjacency differences did not locate an accepted resolution of the full target. [Stanić's 2026 low-rank signed-graph classification](https://doi.org/10.26493/1855-3974.3666.43a) supplies separate signed-support structure, used in the next step; it is not a reconstruction result. Prior-art search is bounded and priority uncertain.

Audit: D, its inverse and all comparisons of resolvents are on K, not the full n-dimensional space where D may be singular. The scalar h is forced over the rational field by a real linear kernel, and h^(-1) really is quadratic by the inverse identity. The two-eigenvalue multiplicities use invertible difference of projectors, not a trace assumption on the midpoint. At a nonzero x the diagonal equality forces both primed and unprimed projections nonzero, else D x=0. The zero-extension test handles only invisible card eigenvectors and does not assume full card simple spectrum. The orthogonal conjugator is built from actual eigenspaces and adjusted to determinant+1 by an allowed reflection; skew bound does not require involutivity. All hypotheses are necessary for the claims as stated. No complete corank-four or unrestricted reconstruction theorem is asserted. Keep on research.
