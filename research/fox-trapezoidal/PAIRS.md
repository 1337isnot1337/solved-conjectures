# Two marked vertices across many pieces

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

We prove an extension of the two-cycle inequality to sums of contractions on two arbitrary trees of directed cycles. This gives Stoimenow's log-concavity conjecture, hence Fox's strict plateau conjecture, for a class of alternating diagrams with coupling of rank one. The conclusion here concerns the absolute Alexander coefficients. For the conjectures see <https://arxiv.org/pdf/2612.39215>, Conjectures 1.1 and 1.2.

## Trees and contractions

Let $A$ be a finite connected balanced directed multigraph. Ignore loops. Give each arc weight $t$ in its own direction and weight one in reverse. Write $T_A$ for the determinant of the row Laplacian $L_A$ with one vertex grounded, and $D_{A;u,v}$ for the corresponding determinant after identifying $u$ and $v$. By convention set $D_{A;u,u}=0$. In grounded coordinates,
```math
 D_{A;u,v}=(e_u-e_v)^{\mathsf T}\mathop{\mathrm{adj}}(L_A)(e_u-e_v).
```
Indeed, with $v$ grounded the relevant minor deletes $u$ as well, and changing the ground preserves this form by integral congruence with the corresponding change of the difference covector. Put $p=|V(A)|-1$. The tree polynomial and every nonzero contraction are reciprocal of degrees $p$ and $p-1$, respectively, by transposition and balance. Both extreme coefficients are positive by strong connectivity. These conventions also work for a graph with several components if one first identifies their grounds and uses pairs lying in the same component.

Write $D_A$ for any fixed nonnegative linear combination of such contractions. Both $T_A$ and every nonzero $D_A$ are log-concave with positive coefficients throughout their degree range. For $D_A$, add the two opposite arcs of weight $s\mu$ between the ends of each pair with multiplier $\mu$. Their Laplacian is $s\mu(e_u-e_v)(e_u-e_v)^{\mathsf T}$. The coefficient of $s$ in the new tree polynomial is exactly $D_A$. Color the forward arcs, reverse arcs and added arcs separately. The log-concavity statement is the [balanced-color tree inequality](https://github.com/1337isnot1337/solved-conjectures/blob/e0cc701430675253c57b34c671426eaedad4d4b6/research/fox-trapezoidal/LEVELS.md) with fixed last count one. For $T_A$ take last count zero.

Split $A$ into pieces $A_i$ by successive one-vertex sums, and project each pair onto each piece by collapsing attached components onto the attachment vertices. Then
```math
 T_A=\prod_i T_{A_i},\qquad
 D_A=\sum_i D_i\prod_{h\ne i}T_{A_h},
 \tag{1}
```
where $D_i$ uses the projected pairs with their original multipliers. In coordinates of independent potential differences in each piece, the grounded Laplacian is block diagonal. A pair difference is the sum of the projected differences by telescoping at the intervening attachment vertices. Applying the inverse matrix and multiplying by the determinant proves (1). Each individual term in the expanded sum is itself a weighted contraction of $A$, using just the two projected vertices of that piece.

## Theorem

Take $A,B$ with such decompositions and contractions $D_A,D_B$. For each choice of one positively weighted projected pair of distinct vertices on each side, require one of the following.

* Both corresponding pieces are directed cycles. The two marks in each cycle can have arbitrary positive gaps.
* At least one of the pieces is symmetric, meaning that its multiplicities in opposite directions agree, or has one mark whose nonloop outgoing arrows all go to the other mark, or whose nonloop incoming arrows all come from the other mark. The other piece is unrestricted.

Then for every $\lambda\ge 0$ the polynomial
```math
                 T_A T_B+\lambda t D_A D_B                         \tag{2}
```
has log-concave coefficients and no internal zeros. In particular two trees of directed cycles work for **all** pairs and nonnegative multipliers. There is no bound on the number of pieces between the two marks.

For the diagram application use the positive primal and negative dual graphs of [the block formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/SPLIT.md), with coupling $C=\gamma(e_u-e_v)(e_r-e_s)^{\mathsf T}$. The difference on each side is taken within a component. Use the single indicated pair on each side. The block determinant at $(z^{-1},z,z^{-1},z)$, multiplied by $z^{p+q}$ where $p,q$ are the two grounded dimensions, gives (2) at $t=z^2$ and $\lambda=\gamma^2$. Indeed a rank-one off-diagonal block contributes just the product of the two tree determinants and the product of the two difference-cofactors times $\gamma^2$, by the matrix determinant lemma. The latter cofactors have total degree two less in the Laplacians. Reversing the two weights on one side transposes that Laplacian and preserves both expressions. Thus (2) is the normalized unsigned Alexander polynomial. Its reciprocity and log-concavity give strict increase up to a single plateau and strict decrease after it.

## Local inequalities

First take a single pair in a single piece on each side. For the condition on outgoing or incoming arrows, ground the specified mark. The sum of the corresponding neighbor vectors is $h=k e_v$ for the other mark $v$ and a positive multiplicity $k$. Use the two-terminal construction in [the split vertex proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/SPLIT.md) with scalar $\sqrt{\lambda}/k$ for $\lambda>0$. This construction for a single piece uses only balance and the displayed coupling and works without a planar realization. Explicitly, put the forward and reverse copies of that piece on the same new internal vertices with their grounds replaced by the two different marks on the opposite side. Give these copies weights $\lambda t/k^2$ and $\lambda/k^2$. Eliminating the new internal vertices gives the update $\lambda t (D_A/T_A)(e_r-e_s)(e_r-e_s)^{\mathsf T}$ if the specified piece is $A$. The internal determinant is $(\lambda/k^2)^p T_A$. Hence (2) is, up to a positive constant, a balanced two-color tree polynomial. The case $\lambda=0$ follows by products. For a symmetric piece $T_A=c(1+t)^p$ and $D_A=c'(1+t)^{p-1}$ with $c,c'>0$. Factor out $c(1+t)^{p-1}$ and use the result for a directed digon with parameter $\lambda c'/c$.

For two directed cycles the required synchronization inequality already appears in Lluis Eriksson's two-block closed three-braid result, <https://doi.org/10.5281/zenodo.24647841>. We give a short proof using a graded algebra. Write $[a]=1+t+\cdots+t^{a-1}$ here. The tree polynomial of a directed cycle of length $n$ is $[n]$ by deleting each possible edge. Contracting marks with gaps $a,b$ yields $[a][b]$ by the one-vertex sum formula, also when a loop results. Let $n=a+b\le m=c+d$ and set
```math
       U=[n][m], \qquad V=[a][b][c][d].
```
All factors, and hence both products, have log-concave coefficient sequences with interval support. We use the usual convolution rule throughout. It follows by multiplying the Toeplitz matrices of the sequences, whose two-rowed minors are nonnegative by the monotone ratios and interval support, and applying Cauchy–Binet. It remains to show that the term linear in $\lambda$ in the log-concavity comparison for $U+\lambda tV$ is nonnegative. By symmetry this is
```math
  2 U_k V_{k-1}-U_{k-1} V_k-U_{k+1} V_{k-2}\ge 0,\qquad
             1\le k\le (n+m-2)/2,
 \tag{3}
```
with subscripts denoting coefficients extended by zero.

For $k\ge n-1$, $U_k=n$ dominates both neighbors. The coefficients of $[c][d]$ are concave on $0,\ldots,m-2$ with exterior neighbors set to zero. For $0\le j\le n-2$ we have $0\le k-1-j\le m-2$, so convolving with $[a][b]$ gives $2V_{k-1}\ge V_k+V_{k-2}$, as needed.

For $k\le n-2$, (3) becomes
```math
           k(V_k-V_{k-1})\le (k+2)(V_{k-1}-V_{k-2}).                 \tag{4}
```
Consider $`R=\mathbb R[x_1,x_2,x_3,x_4]/(x_1^a,x_2^b,x_3^c,x_4^d)`$, with Hilbert series $`V`$. Multiplication $`E`$ by the sum of the variables is injective from degree $`j`$ to $`j+1`$ for $`2j\lt n+m-4`$. Indeed in a factor with $`x^r=0`$, set $`F x^i=i(r-i)x^{i-1}`$, with $`F1=0`$, and give the monomials orthogonal positive squared norms satisfying $`\|x^i\|^2=i(r-i)\|x^{i-1}\|^2`$ for $`1\le i\lt r`$. In the tensor product the sum of these lowering operators is adjoint to $`E`$, and $`FE-EF`$ is $`(n+m-4-2j)I`$ in degree $`j`$. Thus $`\|Ev\|^2-\|Fv\|^2=(n+m-4-2j)\|v\|^2`$.

Consequently $g_i=V_i-V_{i-1}$ for $0\le i\le n-2$ are the dimensions of the quotient by the linear form. This quotient is generated by three variables. In each degree take the monomials outside the leading monomial ideal of its relations, using a graded monomial order. They form a basis by elimination, and they are closed under taking divisors. Every degree $k$ basis monomial gives $k$ deletions of one variable, with repetitions. Every degree $k-1$ basis monomial with exponent vector $\alpha$ receives at most $\sum_{i=1}^3(\alpha_i+1)=k+2$ deletions. This is (4).

## Passing to all pieces

We use a simple fact about finite sums of sequences. At a fixed index suppose every sequence $h$ is positive at that index and every nonnegative linear combination of any two satisfies the log-concavity comparison there, including combinations with one weight zero. Then all their nonnegative linear combinations satisfy it. Indeed each sequence gives a nonempty closed interval, possibly unbounded, in $[0,\infty)$ by
```math
       Q_h(s)=h_{k-1}s^2-2h_k s+h_{k+1}\le0 .
```
If two intervals were disjoint, between them the first quadratic would be increasing from zero and the second decreasing to zero, with both positive. At their crossing in this gap some convex combination would have derivative zero and positive value. This convex quadratic would be positive everywhere, contrary to the comparison for that combination. Thus the intervals intersect pairwise and have a common point, which certifies the comparison for the sum.

Expand (1) into nonzero individual contributions $`C_i`$ on the first graph and $`C'_j`$ on the second, indexing by piece and projected pair together. Set $`U=T_AT_B`$ and $`W_{ij}=tC_iC'_j`$. The local inequalities, multiplied by the unused tree factors, give log-concavity of $`U+\lambda W_{ij}`$ for all $`\lambda\ge0`$. For fixed $`j`$, any nonzero nonnegative sum of the $`W_{ij}`$ is log-concave, since the sum of the corresponding $`C_i`$ is a sum of contractions on the **same** graph $`A`$. Apply the interval argument at every interior index to $`U`$ and this family. All sequences are positive there, since the $`W_{ij}`$ have support from $`1`$ to $`p+q-1`$. We obtain log-concavity of $`U+\lambda t D_A C'_j`$. Repeating the argument with $`j`$ varying proves (2). If either contraction vanishes there is only the product of tree polynomials.

The restriction on the local pairs is essential to this proof. It does not establish the inequality for two unrestricted balanced pieces, even for a single pair on each side.
