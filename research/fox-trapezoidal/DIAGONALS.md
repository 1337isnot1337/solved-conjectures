# Diagonal sums in the first coupling layer

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

Fox’s question asks whether the absolute Alexander coefficients of every alternating knot rise strictly to a single plateau and fall strictly thereafter. The block determinant of <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex> splits the coefficients into layers. This note treats the Alexander specialization of the **first** layer. It permits any number of contacts between the two pieces, extending a three-contact calculation at <https://github.com/1337isnot1337/solved-conjectures/blob/c5850ea1cb9954811de51f4a7123d009065c7531/research/fox-trapezoidal/README.md>.

For directed cycles we show that the rows and columns of the first layer are concave with zero boundary values. A general inequality for rectangular tables then gives strict increase up to a single plateau for the sums on successive diagonals. The last section extends the plateau assertion to a larger class. This still leaves the sum with the higher layers open. Indeed, as the cited block determinant draft points out, the second layer on a four-rim wheel can have coefficients $3,2,3$.

## A diagonal-sum inequality

Suppose a nonnegative array $a_{ij}$ is indexed by $0\le i\le p$ and $0\le j\le q$, where $p,q\ge2$. It vanishes on the boundary and satisfies
```math
 a_{ij}=a_{p-i,q-j},\qquad
 2a_{ij}\ge a_{i-1,j}+a_{i+1,j},\qquad
 2a_{ij}\ge a_{i,j-1}+a_{i,j+1}
```
at all interior points. Let $S_s$ be the sum on $i+j=s$.

**Lemma.** Unless the array vanishes identically, the sequence from $S_2$ through $S_{p+q-2}$ increases strictly to a single plateau and then decreases strictly. Either strict part may be empty. The same conclusions hold on reversing the columns.

**Proof.** Assume $p\ge q$. By the half-turn symmetry $S_s=S_{p+q-s}$. For $q\le s\le p$, sum the horizontal inequality at $i=s-j$ for $1\le j\lt q$ to obtain
```math
 2S_s\ge S_{s-1}+S_{s+1}.
```
For $2\le s\lt q$ multiply the horizontal inequality at $(i,j)$ by $i$ and the vertical one by $j$, then sum over the interior of the diagonal. This gives
```math
 2s S_s\ge (s+1) S_{s-1}+(s-1) S_{s+1}.
```
Indeed at an interior point $(u,v)$ of the preceding diagonal the two weights are $u+1,v+1$. On the following diagonal they are $u-1,v-1$, with a weight of zero for any missing contribution.

Writing $d_s=S_s-S_{s-1}$, this says $(s+1)d_s\ge(s-1)d_{s+1}$. From $q$ to $p$ we already have $d_s\ge d_{s+1}$. The symmetry therefore gives nonnegative differences to the middle, and once zero occurs on that side all later differences up to the middle must be zero. A nonzero array is positive throughout the interior by concavity in each coordinate and the zero boundary. Column reversal preserves every hypothesis.

## Two directed cycles

Take two connected plane Eulerian digraphs $A,B$, with respective weights $X,Y$ and $Z,W$ along and against their arrows. Use row Laplacians with one vertex grounded in each graph, and write $H_A,H_B$ for the adjugates. We use the one-face coupling
```math
 C=\sum_r(e_{a_r}-e_{a_{r+1}})e_{b_r}^{\mathsf T},\qquad
 M=\mathrm{tr}(H_A C H_B C^{\mathsf T}),
```
with indices taken cyclically and grounded coordinates omitted. The lists of marked occurrences on each side follow the boundary of a face, with repetitions allowed. Equivalently one can draw the graph in a disk, joining its marks to successive points of the boundary by disjoint leads, except for common ends at a vertex. The two lists can run in either direction. This is the first layer of the block determinant. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/FIRST.md> for the face formula and the two-root forest argument used below.

**Theorem.** Suppose $A,B$ are directed cycles of lengths $p,q\ge2$. Write
```math
 M=\sum_{i=1}^{p-1}\sum_{j=1}^{q-1}
 a_{ij} X^{p-1-i}Y^{i-1} Z^{q-1-j}W^{j-1}.
```
The coefficient array with an extra zero boundary satisfies all the hypotheses of the lemma. Thus either reciprocal specialization $M(z,z^{-1},z^{\pm1},z^{\mp1})$, if nonzero, has the stated plateau shape in steps of two in the exponent.

**Proof.** First let $B$ be arbitrary with at least two vertices. On the cycle $A$ the successive marked vertices occur in cyclic order, allowing runs at a single vertex. Delete zero differences in $C$, then subdivide each remaining difference into consecutive edge differences with the same mark on $B$. For constant marks on $A$ the coupling is zero. Otherwise there is now one slot for each of the $p$ edges of $A$. Exchange $X,Y$ if needed so that we follow its arrows. This reverses the array in one direction and preserves the conclusions.

Number the vertices of $A$ cyclically by the slots on their outgoing edges. On slot functions set $(P f)(r)=f(r+1)$. Let $D=I-P^{\mathsf T}$ and let $E$ have rows $e_{b_r}^{\mathsf T}$ for the corresponding marks on $B$. The coupling is $DE$ with the ground row dropped from $D$. To avoid ambiguity, write $\bar D$ for this row deletion. We claim
```math
 \bar D^{\mathsf T}H_A\bar D
 =\sum_{i=1}^{p-1}X^{p-1-i}Y^{i-1}(I-P^{-i}).                         \tag{1}
```
Indeed the ungrounded cycle Laplacian factors as $(I-P)(XI-YP^{-1})$. For positive $X\ne Y$, using its inverse modulo constants gives
```math
 \bar D^{\mathsf T} L_A^{-1}\bar D =
 (I-P^{-1})(XI-YP^{-1})^{-1},
```
where $L_A$ denotes the grounded Laplacian. Both sides vanish on constants. Grounding gives the same inverse pairings because the input has sum zero and the output takes differences. The tree determinant is $(X^p-Y^p)/(X-Y)$ by deleting one edge. Multiplying by this determinant gives (1) by a geometric sum, hence the identity holds as a polynomial.

Put $R=E H_B E^{\mathsf T}$. By (1) the coefficient $m_i$ of $X^{p-1-i}Y^{i-1}$ in $M$ is $\mathrm{tr}((I-P^{-i})R)$. This formula gives zero at $i=0,p$ as well. Thus
```math
 2m_i-m_{i-1}-m_{i+1}
 =-\mathrm{tr}(P^{-i}D^{\mathsf T}R D)
 \qquad(1\le i\lt p).                                                \tag{2}
```
The columns of $E^{\mathsf T}D$ are consecutive differences of marks of $B$. Every off-diagonal entry of $D^{\mathsf T}R D$ is therefore coefficientwise nonpositive. To recall why, ground the second vertex of the column difference. A positive contribution to the pairing with the row difference would require two disjoint trees connecting alternating pairs of boundary occurrences. Such connections cannot be drawn in a disk. The two-root forest formula in the first-layer note gives exactly this pairing. As $P^{-i}$ has zero diagonal, (2) is coefficientwise nonnegative.

This proves concavity in the first coordinate, even for arbitrary $B$. For a second cycle use the same argument with the sides exchanged, since
```math
 C^{\mathsf T}=\sum_r(e_{b_r}-e_{b_{r-1}})e_{a_r}^{\mathsf T}.
```
Reversing the cyclic indexing if necessary gives the required form. Finally exchanging both variable pairs transposes both adjugates and leaves the trace unchanged. This proves the half-turn symmetry. The two Alexander specializations correspond to the two choices of diagonal direction, so the lemma applies.

## Extension by splitting and removing opposite pairs

Ignore loops. Consider connected disk graphs obtainable by the following recursive rules.

* A single vertex and each directed cycle are allowed.
* A graph split at one vertex into two allowed graphs is allowed.
* For a pair of opposite arcs, delete the pair, keeping a connected graph. If the result and the graph obtained from it by identifying the two endpoints are allowed, then the original graph is allowed.

We require the operations to respect the disk drawing. In a split project the marks onto either piece by collapsing the other piece to their common vertex. In an identification project the marks to their images. Use the same cyclic list of occurrences throughout. For instance these rules include trees of directed cycles and permit opposite pairs drawn along noncrossing chords.

For two allowed graphs the specialized first layer is zero or has the same strict plateau property. Here we make no claim of ordinary row concavity once these operations are used.

To prove this, set $T_A=\det L_A$ and use
```math
 [r]=z^{r-1}+z^{r-3}+\cdots+z^{1-r}\qquad(r\ge1).
```
A reciprocal polynomial of fixed parity with nonnegative coefficients has the strict plateau property exactly when it is a positive combination of brackets with indices forming an interval in steps of two. Indeed the coefficient of $[j+1]$ is the difference of the coefficients at $z^j$ and $z^{j+2}$ for $j\ge0$. The property is closed under products by
```math
 [r][s]=\sum_{j=0}^{\min(r,s)-1}[r+s-1-2j].
```
The intervals in the product have consecutive indices in the required parity, since adjacent choices of $r$ or $s$ change each endpoint by at most two. A sum of such polynomials with the same top exponent also has this property.

The ordinary tree polynomials after reciprocal substitution have this property, with top exponent equal to their rank (number of vertices minus one). This follows from log-concavity for positive circulations, Theorem 1.5 at <https://arxiv.org/pdf/2609.33651>, or from the balanced color argument at <https://github.com/1337isnot1337/solved-conjectures/blob/e0cc701430675253c57b34c671426eaedad4d4b6/research/fox-trapezoidal/LEVELS.md>. Balance and connectivity provide a directed tree in either direction.

Induct with the further assertion that the top exponent of a nonzero specialized $M$ is the sum of the ranks minus two. This holds for cycles by the strict positivity of the interior of the array. Set $M=0$ for a one-vertex piece. In a split $A=A_1\vee A_2$, ground the common vertex to obtain
```math
 M(A,B)=T_{A_2}M(A_1,B)+T_{A_1}M(A_2,B).
```
Indeed the grounded Laplacian is block diagonal and the two blocks of $C$ are the projected couplings. For the opposite-pair operation with deletion $U$ and identification $V$ we have
```math
 M(A,B)=M(U,B)+(X+Y)M(V,B).
```
To see this, ground one endpoint of the pair. Its contribution to $L_A$ is $X+Y$ in the other endpoint’s diagonal entry. The coefficient of this entry in each adjugate pairing is the pairing after deleting the same row and column, with both test vectors restricted. This follows by expanding the bordered determinant for the pairing. The deletion gives exactly the identification $V$ and its projected coupling. After reciprocal substitution the extra factor is $[2]$. All nonzero terms in both recursions have the asserted common top exponent, and both operations are available on either graph. This proves the extension.
