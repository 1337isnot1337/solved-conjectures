# Three marked vertices in Fox’s trapezoidal conjecture

**Earlier link results.** [Azarpendar, Juhász and Kálmán, Theorem 2.20](https://arxiv.org/pdf/2406.08662v1#page=24) prove the trapezoidal conjecture for a diagrammatic plumbing of two special alternating links. [Theorems 2.22 and 2.23](https://arxiv.org/pdf/2406.08662v1#page=33) include iterated plumbings and diagrammatic Murasugi sums of special alternating links with each sum of length less than three. Their length condition concerns the link diagrams. The hypotheses here describe a coupling of directed graphs. Log-concavity of coefficients is stronger than trapezoidality in this setting.

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3039, ProofAtlas rank 491 at <https://www.proofatlas.ai/open-problems/#problem-fox-strict-trapezoid-alternating-knot-alexander-polynomial>.
The question asks whether the absolute Alexander coefficients of every alternating knot rise strictly to one central plateau and then fall strictly. The constant case is included. This is the shape question attached to Problem 12 in R. H. Fox, *Some problems in knot theory* (1962). See the historical statement at <https://www.mdpi.com/2073-8994/16/4/495> and Conjecture 1.1 at <https://arxiv.org/pdf/2612.39215>.

The following notes address different parts of the coefficient problem.

* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/SPLIT.md> proves Stoimenow’s log-concavity and Boninger’s six exchange inequalities for mixtures of symmetric, uncoupled and split vertex pieces on one side. The other side is unrestricted and the total coupling rank can be arbitrarily large. The tree and determinant comparisons are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/check_split.py>.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/PAIRS.md> gives log-concavity for coupling by one pair of marks on each of two trees of directed cycles. It allows nonadjacent marks and proves a stronger polynomial inequality for nonnegative sums of contractions. Exact checks are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/check_pairs.py>.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/SYMMETRIC.md> proves log-concavity of the absolute Alexander coefficients and of Boninger’s six coefficient lines for arbitrary coupling rank when either checkerboard side is symmetric.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/LEVELS.md> gives mixed volumes for the joint counts of Crowell trees and inequalities at fixed winding levels.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/FIRST.md> proves row and column log-concavity in the first coupling layer and all six coefficient comparisons for the three-mark gluing.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/QUOTAS.md> strengthens these inequalities using mixed volumes of projected hypersimplices. Each row or column becomes concave after taking a root whose order is a cycle rank. Exact checks of the vector counts and tree comparisons are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/check_quotas.py>.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/VECTORS.md> extends the three-mark argument to a two-column factorization with several pieces and at most two nonsymmetric responses, using a volume formula for balanced vector lists.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/DIAGONALS.md> gives strict increase to a plateau in the first layer for two directed cycles with arbitrarily many contacts and an extension by splitting and contraction.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/SKEW.md> counts three-component forests to compare two relative orientations in the first layer.
* <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/SHIFT.md> gives an all-layer tree formula and log-concavity after translating one argument of the polynomial for a gluing along a face. Removing the translation remains open.

For finite checks of the new identities see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/check_skew.py> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/check_transformations.py>. The first compares forest sums to cofactors. The second compares the subdivision construction with complementary trees, evaluates the translated determinant directly against the slot graph and checks concavity on several wheels.

**Partial result.** For two directed cycles with three marked vertices each, we give a positive formula for the mixed term in their gluing, for arbitrary six gap lengths and either orientation. A deletion and contraction argument extends the formula to a class of Eulerian graphs defined below. This proves the trapezoidal and signature bounds for alternating diagrams with the specified two-block checkerboard form. The general conjecture remains open in this work.

## Context

We use Boninger’s spanning tree model at <https://arxiv.org/abs/2608.28484> and Gao and Yuan’s Theorem 1.5 at <https://arxiv.org/pdf/2609.33651> on tree polynomials of positive circulations. The block determinant, the reduction to a three-terminal mixed coefficient and the argument that rules out gaps come from Instanton31’s block determinant draft at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex>, span-ten draft, Sections 6–7 at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/06-span-ten/fox-span-ten.tex> and spectral cuts draft at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/07-spectral-cuts/fox-spectral-cuts.tex>.
In particular, positivity of the mixed term was checked there for incident ranks at most seven with sum at most twelve and proved in certain unbounded cases. We address the mixed term itself. Some underlying links can also be treated by other arguments, including results about alternating closed three-braids.

## Tree polynomials and the claim

Put
```math
[r]=\frac{z^r-z^{-r}}{z-z^{-1}},\qquad c_r=\frac{z^r+z^{-r}}2.
```
Here $[0]=0$ and $[-r]=-[r]$. Call a polynomial character-positive if it is a nonnegative real combination of $[r]$ for positive integers $r$. This property is preserved by products since
```math
[r][s]=\sum_{j=0}^{\min(r,s)-1}[r+s-1-2j]
\qquad(r,s\ge1).
```
For a reciprocal Laurent polynomial of fixed parity, the coefficient of $[j+1]$ is the difference of the coefficients at $z^j$ and $z^{j+2}$ for $j\ge0$. Thus character-positivity gives weak unimodality. Strict increase up to a single plateau also requires the positive differences to have no gaps in steps of two.

Take a finite connected Eulerian directed multigraph $X$, ignoring loops. Replace each arc by weight $z$ in its own direction and $z^{-1}$ in reverse. Let $L_X$ be the row Laplacian with one row and the corresponding column removed. Set $F_X=\det L_X$. For three ordered vertices, let $G_X$ be the tree polynomial after identifying them. Unless stated otherwise the marks are distinct. We call $p=|V(X)|-1$ the rank. Grounding the third mark and putting the first two marks before the remaining vertices, let $S_X$ be the two-by-two Schur complement after eliminating the unmarked vertices. Write $P_X=G_X S_X$. The eliminated determinant is $G_X$ by grounding all three marks. In particular
```math
\det P_X=F_X G_X .
```

For a second such graph $Y$ of rank $q$, glue the corresponding three vertices, with the two graphs otherwise disjoint. Give arcs from $X$ an extra weight $u$ and those from $Y$ an extra weight $v$. The tree polynomial of the union is
```math
u^{p-2}v^{q-2}
\big(u^2 F_XG_Y+uv M(X,Y)+v^2 G_X F_Y\big),
\qquad
M(X,Y)=\mathop{\mathrm{tr}}\big(\mathop{\mathrm{adj}}(P_X) P_Y\big).
```
Indeed the Schur complement is $u S_X+v S_Y$ and the eliminated factors are $u^{p-2}G_X$ and $v^{q-2}G_Y$.

**Theorem.** $M(X,Y)$ is character-positive for any markings and either choice of arrow reversal when both graphs are in the following class.

1. A single vertex and every simple directed cycle belong to the class.
2. Identifying one vertex of each of two members gives another member.
3. Suppose two opposite arcs join distinct vertices. Delete this pair to get a connected graph $H$. If $H$ and the graph obtained from $H$ by identifying those two vertices are members, the original graph is a member.

In particular this allows trees of directed cycles, with no bound on their lengths or number. It also allows opposite arc pairs inserted along noncrossing chords of any individual cycle. Deleting a chord pair removes one chord, and contracting its endpoints splits the cycle into two cycles meeting at one vertex, ignoring loops. Every remaining chord lies on one of the two arcs by noncrossing, so induction applies.

## A three-terminal formula

Extend $P_X$ to a three-by-three matrix with zero row and column sums by restoring the third mark. Let $D_i$ be its three diagonal entries and $K$ its entry in position $(1,2)$ minus its entry in position $(2,1)$. Write $E_i,H$ for the corresponding quantities of $Y$. Expansion gives
```math
2M=\left(\sum_i D_i\right)\left(\sum_i E_i\right)
    -2\sum_i D_i E_i+ KH .
```
Indeed the sum of the two off-diagonal entries of $P_X$ is $D_3-D_1-D_2$. This determines them together with $K$.

For a directed cycle, write $a_i$ for the length of the arc between the other two marks that avoids mark $i$ in its interior. Let $n=a_1+a_2+a_3$. We have
```math
D_i=[a_i][n-a_i],\qquad K=\pm(z-z^{-1})\prod_i[a_i].
```
To see the first formula, ground the other two marks. This identifies them, giving two cycles of lengths $a_i$ and $n-a_i$ meeting in one vertex. A directed cycle of length $r$ has tree polynomial $[r]$ by deleting one edge at a time. For the second formula the internal determinant of a directed path of length $r$ is $[r]$ by the tridiagonal recurrence with diagonal $z+z^{-1}$ and off-diagonal product one. Its effective off-diagonal entries are $-z^r/[r]$ and $-z^{-r}/[r]$ by cofactors. Multiply their difference on the path between marks 1 and 2 by the product of the three internal determinants. Reversal changes the sign.

Let the second cycle have corresponding lengths $d_i$ and total $m$. Exchange the cycles if necessary so $n\ge m$. Let $s$ be the product of the signs in the two skew entries. The useful identity is
```math
M=\sum_{i=1}^3 [a_i][n-a_i+s d_i]\prod_{j\ne i}[d_j]
       - s[n]\prod_j[d_j].
```

For verification, the addition law $[r+t]=[r]c_t+c_r[t]$ gives
```math
\sum_j E_j-2E_i=2c_{d_i}\prod_{j\ne i}[d_j].
```
Use this in the formula for $2M$. Expanding the proposed identity by the same addition law, the terms with $c_{d_i}$ now agree. The remaining terms agree because
```math
\sum_i [a_i] c_{n-a_i}
  =[n]+\tfrac12(z-z^{-1})^2\prod_i [a_i].
```
This follows by multiplying both sides by $2(z-z^{-1})$ and collecting the terms at exponents $\pm n$ and $\pm(n-2a_i)$.

The signs in the identity can be removed completely.

- For $s=1$, choose $i$ with $a_i\ge d_i$, possible since $n\ge m$. Combine the final term with this summand, using
```math
[a_i][n-a_i+d_i]-[n][d_i]=[a_i-d_i][n-a_i].
```
- For $s=-1$, at most one $i$ has $a_i+d_i>n$ since the total is $n+m\le2n$. If such an $i$ exists, combine that summand with the final term, using
```math
[a_i][n-a_i-d_i]+[n][d_i]=[n-a_i][a_i+d_i].
```

Both equalities follow directly from the bracket definition. All remaining factors have nonnegative arguments. This proves the theorem for the two cycles.

## Closure under the graph operations

Allow the marks $x_1,x_2,x_3$ to coincide. Use any ground and let $U$ have columns $e_{x_1}-e_{x_3}$ and $e_{x_2}-e_{x_3}$, with the ground coordinate omitted. Define
```math
R_X=U^{\mathsf T}\mathop{\mathrm{adj}}(L_X)U,
\qquad P_X=\mathop{\mathrm{adj}}(R_X).
```
For a single vertex put $R_X=0$ and $F_X=1$. With distinct marks, block inversion gives $R_X=F_X S_X^{-1}=\mathop{\mathrm{adj}}(G_X S_X)$, so this agrees with the previous definition. The grounded inverse pairs zero-sum currents with potential differences. This is independent of ground because the full row and column sums vanish, and the kernel consists of constants for real $z>0$. The identities therefore hold over rational functions of $z$ as well.

If all three marks agree then $P_X=0$. If exactly two agree, $K=0$ and the diagonal triple is a permutation of $(0,F',F')$, with $F'$ the tree polynomial after identifying the two distinct vertices. Indeed all nonzero columns of $U$ are the same difference up to sign. Its quadratic form in the adjugate is $F'$ by grounding one of the vertices and deleting the other. The formula for $2M$ now gives $M=F'E_i$ where $i$ is the zero position. Each $E_i$ with distinct marks is the tree polynomial obtained by identifying the other two marks of $Y$, by the same grounded minor calculation. With repetitions it is zero or another such tree polynomial. These are all character-positive by the positive circulation theorem.

For a one-vertex union of $A,B$, project the marks into each summand by collapsing the other summand to the shared vertex. Ground there. Block diagonality and linearity of the adjugate in size two give
```math
P_X= F_B P_A + F_A P_B.
```
For the opposite arc operation write $H'$ for the identification of the endpoints in $H$. Then
```math
P_X=P_H+[2]P_{H'}.
```
In fact, ground one endpoint and write $e$ for the other coordinate. The Laplacian changes by $[2]ee^{\mathsf T}$. For each pair of columns $u,v$ of $U$, the scalar $u^{\mathsf T}\mathop{\mathrm{adj}}(L_H+t ee^{\mathsf T})v$ is affine in $t$. Its linear coefficient is the same adjugate pairing after deleting the row and column of $e$ and the coordinate of $e$ in both currents. This follows by expanding the bordered determinant with extra column $v$, extra row $u^{\mathsf T}$ and bottom right entry zero. The deleted matrix and currents are those of $H'$ with the projected marks. Take $t=[2]$ and use linearity of the two-by-two adjugate again.

Since $M$ is bilinear in the two matrices and character-positive polynomials are closed under addition and multiplication, induction proves the theorem. Equivalently, it suffices that each $P$ be a sum of responses of directed cycles and repeated-mark responses with character-positive scalar factors. Whether all Eulerian graphs admit such a decomposition is a separate question.

## Consequence for an alternating diagram

Here are the precise hypotheses for applying the theorem. In the checkerboard determinant of an oriented connected alternating diagram, take the positive primal and negative dual Eulerian graphs as in the cited block formula, reversing arrows on one side to absorb the two opposite substitutions. Assume the two graphs after dropping isolates are connected members $X,Y$ of the class above. Assume further that the coupling between them has the following form, up to a global sign and relabeling of three distinct vertices on each side,
```math
C=U D V^{\mathsf T},\qquad
D=\begin{pmatrix}1&0\\-1&1\end{pmatrix}.
```
Here $U,V$ are the two matrices of terminal differences. For example, this is the expansion of a cyclic sum of three differences
```math
\sum_{i=1}^3(e_{x_i}-e_{x_{i+1}})e_{y_i}^{\mathsf T},
\qquad x_4=x_1,
```
after deleting the two ground coordinates. In these conventions the centered absolute Alexander polynomial and the absolute signature are
```math
\mathcal F(z)=\det\begin{pmatrix}L_X&C\\-C^{\mathsf T}&L_Y\end{pmatrix},
\qquad |\sigma|=|p-q|.
```
These are the checkerboard identities in the cited spectral cuts draft, Section 5. The variable $z$ records half-powers of the usual Alexander variable, so consecutive degrees here differ by two.

The determinant lemma gives
```math
\mathcal F=F_XF_Y+
  \mathop{\mathrm{tr}}(R_X D R_Y D^{\mathsf T})+G_XG_Y.
```
Indeed the rank-two correction uses $R_X/F_X$ and $R_Y/F_Y$ and $\det R_X=F_X G_X$, with the analogous identity for $Y$. The trace is one of the mixed terms above. To check this, set
```math
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
DJ=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}.
```
Then $D R_Y D^{\mathsf T}=(DJ)P_Y^{\mathsf T}(DJ)^{\mathsf T}$. Transposition reverses all arrows, and the two columns of $DJ$ are the images of the two terminal differences under a cyclic permutation of the three labels. Thus this is $P_Y$ with reversal and relabeling. The theorem proves character-positivity of the trace.

For completeness, the no-gap argument from Instanton31 applies as follows. For a character-positive polynomial write its support here for the indices $j\ge0$ with positive coefficient of $[j+1]$. By Gao and Yuan each tree polynomial is reciprocal with positive log-concave ordinary coefficients in steps of two. Its support is an interval in that parity ending at its rank. Products of such sequences remain log-concave, by the two-by-two minors of their Toeplitz matrices and Cauchy–Binet.

The support of $F_X F_Y$ contains every index from $|p-q|$ to $p+q$ of the right parity, by the product of the top characters. Let $b$ denote its minimum. The support of $G_XG_Y$ ends at $p+q-4\ge |p-q|$ since $p,q\ge2$. Only a gap strictly below $b$ needs attention. If $b>1$, the two support intervals of $F_X,F_Y$ must be separated by distance $b$ by the character product rule. After exchanging sides, the minimum index of $F_X$ is $b+q$. Thus $F_XG_Y$ has minimum at least $b+2$.

For $t>0$, the gluing formula makes
```math
A(t)=F_XG_Y+tM+t^2 G_XF_Y
```
a positive scalar multiple of another Eulerian tree polynomial. Here $M$ includes the indicated relabeling and reversal. Let $h_j(t)$ be the coefficient at $z^j$. For $2\le j\le b$ in the right parity the three numbers $h_{j-2}(0),h_j(0),h_{j+2}(0)$ are equal and positive. Differentiate $h_j(t)^2-h_{j-2}(t)h_{j+2}(t)\ge0$ from the right at zero, where equality holds. The result is
```math
h'_{j-2}(0)-h'_j(0)\le h'_j(0)-h'_{j+2}(0).
```
Consequently every positive character coefficient of $M$ below $b$ connects to $b$. All three summands are character-positive, and the support of the sum is an interval. This proves strict increase to a single plateau, with plateau width at most $|p-q|+1$.

The proof does not cover an arbitrary pair of three-terminal responses or general higher-rank couplings. In particular, the computation of a single mixed term cannot justify positivity of each layer at arbitrary coupling rank.

## Check

Run `python3 check_cycles.py` in this directory. The script compares the bracket formula against an enumeration of spanning trees of the glued graphs. It takes all ordered positive triples with sums from three to seven on each side, both choices of relative orientation and four additional comparisons with larger gaps. It checks symmetry and the consecutive coefficient inequalities in each case. The general argument uses no enumeration.
