# The entire eight-cell grid rank-four ambiguity is impossible

28 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This closes the surviving distinct-quadratic pencil in [RANK-FOUR-EIGHT-GRID-PENCIL.md](RANK-FOUR-EIGHT-GRID-PENCIL.md) by integer spectral constraints and exact multiplicity inequalities. Together with the earlier coincident-pencil exclusion, it rules out every signed twin blowup of the one-cell deletion of F6 at full ordinary walk corank four, with arbitrary graph order and unchanged exterior. It does not resolve other eight-type signed cores, corank four in general, or Kelly–Ulam. Direct written self-audit only; no independent review, formal verification or priority claim.

## 1. Setup and remaining spectral case

Assume two simple graphs have equal ordinary vertex-deleted multisets, with matched deleted card occurrences identifying their labels. Write A,A' for the matched adjacencies and D=A'-A. Suppose the common walk-invisible space K has dimension four and D has rank four. Assume the nonzero projective row types of D form the signed 3-by-3 grid core with cell (3,3) removed, up to switching isomorphism and arbitrary signed class multiplicities. This is the hypothesis of the preceding eight-grid proof.

Use its four balanced tensor columns f,h,k,g, with D_1=fg^T+gf^T and D_2=-hk^T-kh^T, D=D_1+D_2. The preceding proof gives the two quadratic coefficient decomposition, excludes its coincident case, and shows that in the surviving distinct case the invisible spectrum of both graphs must have the form

```math
\mu_0,\mu_0,\mu_1,\mu_2,
\qquad \mu_1\ne\mu_2,
\qquad (\mu_1-\mu_0)(\mu_2-\mu_0)>0.
```

The two quadratics in the resolvent difference are (z-mu_0)(z-mu_1) and (z-mu_0)(z-mu_2). Thus there is a unique doubled eigenvalue and it is extremal. The same proof gives card-permutation rank bounds at all four side-cell omissions, yielding at most eight sites in each of the four corresponding five-cell changed paired-fingerprint supports.

Write the positive integer class sizes in the array

```math
\begin{pmatrix}
a&b&x\\
c&d&w\\
y&z&0
\end{pmatrix}.
```

Here a,b,c,d are the four corner sizes, and x,y,z,w the four side sizes. Uppercase X,Y denote graph sets elsewhere, not these scalar sizes. We use lower-case z as a side size in the remaining proof; no spectral parameter occurs below.

In the tensor basis of the preceding proof, f, g, h, k have squared norms

```math
F_2=a+x+y,\quad G_2=d+z+w,\quad
H_2=b+x+z,\quad J_2=c+y+w.
```

Each is an even integer because the corresponding balanced column has coefficients +/-1 throughout its support. Also their cross inner products in the *raw*, unnormalized columns are

```math
\langle f,h\rangle=x,\quad
\langle f,k\rangle=y,\quad
\langle g,h\rangle=z,\quad
\langle g,k\rangle=w .
```

All these are positive (the unique common side cell's two column entries have the same signs). Within a pair f,g or h,k, the supports are disjoint.

## 2. The gaps have explicit integer formulas

At the simple eigenvalues, the rank-one spectral projectors have the exact form derived previously. In raw column coordinates write unit invisible eigenvectors of A and A' as

```math
u_1=\alpha f+\beta g,\quad u'_1=\alpha f-\beta g,
\qquad u_2=\gamma h+\delta k,\quad u'_2=\gamma h-\delta k,
```

where alpha,gamma>0 and beta,delta nonzero. The primed and unprimed cross orthogonality gives, on adding and subtracting,

```math
\alpha\gamma x+\beta\delta w=0,\qquad
\alpha\delta y+\beta\gamma z=0 .
```

Dividing these nonzero equalities yields the raw ratios

```math
r=|\beta/\alpha|=\sqrt{xy/(zw)},\qquad
s=|\delta/\gamma|=\sqrt{xz/(yw)}.
```

Let R=sqrt(xyzw)>0. Then r=xy/R, s=xz/R. By the unit norm equations and disjoint supports, alpha²=1/(F_2+r² G_2) and gamma²=1/(H_2+s² J_2). The residues at the two simple eigenvalues equal D_1/(mu_1-mu_0) and D_2/(mu_2-mu_0); comparing them with the differences of the two rank-one projectors gives

```math
-2\alpha\beta=1/(\mu_1-\mu_0),
\qquad
-2\gamma\delta=-1/(\mu_2-\mu_0).
```

Using the absolute values of the gaps, we obtain

```math
L_1=|\mu_1-\mu_0|=\frac{F_2/r+rG_2}{2}
=\frac{F_2zw+G_2xy}{2R},
\qquad
L_2=|\mu_2-\mu_0|=\frac{H_2/s+sJ_2}{2}
=\frac{H_2yw+J_2xz}{2R}.
```

These formulas do not assume rational eigenvalues in advance.

The full all-ones walk matrix is integral, so its orthogonal complement K is a rational subspace. Restriction of the rational operator A to its invariant rational space K has a rational matrix in a rational basis, and therefore its characteristic polynomial is rational. In the present three-distinct-eigenvalue case, the monic greatest common divisor of that degree-four characteristic polynomial and its derivative is precisely the linear factor t-mu_0, since the sole repeated eigenvalue is mu_0 of multiplicity two. As the gcd is rational, mu_0 is rational. Every eigenvalue of A is an algebraic integer because A is integral, so mu_0 is an integer.

The two simple gaps have the same sign before taking absolute values. Thus rationality of the trace on K implies that their positive sum L_1+L_2 is rational: it is the absolute value of trace(A|K)-4mu_0. But the two displayed gap numerators are strictly positive integers, and have common denominator 2R. Their sum is a positive rational number only if R is rational. Because xyzw is a positive integer, this means R is a positive integer. The gap formulas now make mu_1,mu_2 rational as well; as algebraic integers they too are integers. In summary,

```math
xyzw\text{ is a perfect square},\qquad
L_1,L_2\in\mathbb Z_{>0},\qquad L_1\ne L_2 .
```

The last inequality follows from distinct simple eigenvalues on the same side of mu_0. This arithmetic obstruction would fail without the proved extremal-double-root condition, since opposite signed gaps could cancel in the trace.

## 3. Card constraints on the eight class sizes

Let S=x+y+z+w and C=a+b+c+d. The four side omitted classes have changed paired supports consisting of the two corners in the opposite row or column and the three side classes other than the omitted one, as derived in the preceding proof. Each of these supports contains at most eight sites. The exact four inequalities are therefore

```math
c+d+S-x\le8,\qquad a+b+S-w\le8,
\qquad b+d+S-y\le8,\qquad a+c+S-z\le8 .
```

In particular 2C+3S<=32. Since C>=4, it follows S<=8; and S>=4 by positivity. The parity conditions from the balanced f,g,h,k are, explicitly,

```math
a+x+y,\quad b+x+z,\quad c+y+w,\quad d+z+w
\quad\text{all even}.
```

We now use only these exact four inequalities, positivity, parity, and the arithmetic constraints in section 2. This involves no enumeration of graphs by their order, and does not bound the exterior.

## 4. Exhaust the side sizes with square product

For four positive integers summing between four and eight, the multisets with square product are precisely

```math
\begin{array}{c|l}
S&\{x,y,z,w\}\\\hline
4&\{1,1,1,1\}\\
5&\text{none}\\
6&\{2,2,1,1\}\\
7&\{4,1,1,1\}\\
8&\{3,3,1,1\},\ \{2,2,2,2\}.
\end{array}
```

For completeness this follows by partitioning the excess S-4 (0 through 4) among four baseline ones: excess 0 gives product 1; excess 1 gives 2; excess 2 gives 3 or 4; excess 3 gives 4,6,8; excess 4 gives 5,8,9,12,16, so exactly the displayed square products. The remaining reasoning is symbolic in a,b,c,d.

We may interchange the two first grid rows, interchange the two first columns, and transpose the grid when listing cases. These permute the side pairs {x,w} (column 3) and {y,z} (row 3), and their respective two choices; they preserve the multiplicity inequalities and the fact that the two diagonal tensor summands have either distinct or coincident quadratics. A row or column exchange can swap the two simple gap labels, which does not affect the required integrality and inequality.

**Case S=4.** All side sizes are one. By parity a,b,c,d are positive even integers, at least two. Each corner-row/column pair has sum at most five by the inequalities. A pair of even integers has even sum, so it must be exactly four. Hence all four corners equal two and F_2=G_2=H_2=J_2=4. Both ratios r,s are one. The gap formulas give L_1=L_2=4, a contradiction.

**Case S=6, two size-two sides in the same side pair.** By transposition take x=w=2, y=z=1. The parity requirements make all corners positive odd integers. The column inequalities b+d+S-y<=8 and a+c+S-z<=8 make both column sums at most three. Positive odd corner entries imply each column sum is exactly two, hence all corners equal one. Therefore F_2=G_2=H_2=J_2=4 and r=s=1. Again the gap formulas give L_1=L_2=4, impossible.

**Case S=6, two size-two sides in different side pairs.** By row/column relabeling take x=y=2, z=w=1. Parity forces a,d even (at least two) and b,c odd (at least one). The inequalities with omitted w=1 and z=1 give a+b<=3 and a+c<=3. Thus a=2,b=c=1 exactly. The remaining row and column inequalities give c+d<=4 and b+d<=4, so d<=3 and its parity forces d=2. In this case F_2=6,G_2=4,H_2=J_2=4, R=2, and r=2. Consequently

```math
L_1=\frac{6/2+2\cdot4}{2}=\frac{11}{2},
```

contradicting integrality. There is no assumption on which simple eigenvalue is larger; one of the two gaps is nonintegral.

**Case S=7.** Relabel the unique size-four side as x=4 and take y=z=w=1. Parity forces a,b odd and c,d even, hence each corner column has sum at least three. But, for example, b+d+S-y<=8 gives b+d<=2, contradiction.

**Case S=8.** Either all four side sizes are odd (the 3,3,1,1 multiset) or all four are even (2,2,2,2). All corners are therefore even, so C>=8. This violates 2C+3S<=32, since 16+24=40.

All square-product multisets and their distinct relative positions have now been excluded. This proves the remaining distinct-pencil branch impossible. Combined with the coincident-pencil proof in the preceding note, no eight-cell signed grid full-rank ambiguity can satisfy the ordinary-deck conditions at walk corank four.

## 5. Scope, prior art and audit

This closes the one-cell deletion of F6 in the [known Stanić rank-four signed-graph classification, Theorem 4.3 and Fig. 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272). The full nine-cell F6 case was excluded in [RANK-FOUR-NINE-TYPE-EXCLUSION.md](RANK-FOUR-NINE-TYPE-EXCLUSION.md). Other eight-type maximal extensions, proper subcores with fewer types, disconnected two-rectangle ambiguity, and rank-two switches still require work. The full conjecture remains open; [ProofAtlas's working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits the earlier quadratic-frame and higher-rank ambiguity program and publicly retains unfinished obligations. Its full retained source is inaccessible, so exact priority is uncertain. The current bounded primary-source search found no accepted general resolution or a prior theorem matching this specific branch. We do not claim novelty for known signed-matrix classification or standard rational/integer spectral facts.

Self-audit: the input from the preceding proof is the distinct shared-root pencil with exactly one doubled extremal eigenvalue, equal-projection weights, all side card invisible spectra simple, and five-cell paired-support size at most eight. The gap calculation uses raw f,g,h,k rather than normalized vector coefficients; their pairwise supports and inner products were explicitly determined. Both gap formulas are positive, and all four signed columns are in K, making squared norms even. Rationality of the invisible characteristic polynomial is from its rational invariant space, not the generally irrational orthogonal projection basis. The repeated root is uniquely forced by the rational gcd; the absolute trace identity uses the same-side property; rational algebraic integers are integers. The table of side multisets is exhaustive because 4<=S<=8 is a proved structural bound, not a sampled graph-size range. Grid row, column and transpose symmetries account for the two relative positions of the size-two side pair and the sole size-four side. All remaining corner bounds are deduced with their individual parities; the identical-gap and fractional-gap contradictions use the exact spectrum and not numerical approximation. No external review/formal verification or full corank-four conclusion. Keep on research.
