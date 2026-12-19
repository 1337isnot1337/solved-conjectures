# Kelly–Ulam: degree-pair resolvent tests for checkerboard ambiguity

**Status:** proved deck invariant and conditional switching certificates. A research continuation of the deficient rooted lattice method, not a resolution of Kelly–Ulam. Direct written audit only; no independent review, formal certification, or priority claim.

## 1. A two-variable grouping of squared resolvent entries

For a finite simple graph on at least three vertices put $P(z)=\det(zI-A)$, $R(z)=(zI-A)^{-1}$, and let $E_r$ be the diagonal projection onto the original degree-$`r`$ vertices. The ordinary vertex deck determines the following rational function for every ordered degree pair:
```math
 F_{rs}(z)=\mathop{\mathrm{tr}}(E_r R(z) E_s R(z))
 =\sum_{d(u)=r,\ d(v)=s}R_{uv}(z)^2 .
```

Indeed, Tutte's theorem gives $P$. For each singly deleted card the omitted degree is the parent edge count minus its edge count, and Jacobi's complementary-minor identity gives $R_{uu}=P_{-u}/P$. By the [degree-tagged two-deletion lemma](DEGREE-TAGGED-TWO-DECK.md), for each unordered pair of omitted degrees the deck gives the multiset of polynomials $P_{-uv}$. Jacobi gives
```math
 P_{-uv}/P=R_{uu}R_{vv}-R_{uv}^2 \qquad(u\ne v).
```
Set $S_r=\sum_{d(u)=r}P_{-u}/P$. Thus for distinct $r,s$, subtract the sum of these minors in bucket $\lbrace r,s\rbrace$ from $S_r S_s$. For equal degrees, subtract twice the sum over unordered distinct pairs in the bucket from $S_r^2$. In the equal-degree case this includes the diagonal squares, as required. No matching of individual card copies or of individual endpoints in a bucket is needed.

This also applies to the complemented deck (the labels then correspond to complementary degrees). Equivalently these functions give the second-order coefficients of the normalized multivariate determinant with a separate scalar diagonal perturbation for each original degree class, together with the first-order sums $S_r$. This statement does not assume arbitrary higher degree-tagged deletion levels are reconstructible.

## 2. Exact necessary equations on the missing operator

Under the hypotheses and alignment of [deficient rooted lattices](DEFICIENT-ROOT-LATTICES.md), write $W=L\otimes\mathbb R$, and put the normalized sign directions into an isometric column matrix $V$, so its columns are $v_i=\epsilon_i/\sqrt{|B_i|}$. The adjacency is the direct sum of its restriction to $W$ and a symmetric matrix $Q$ on the missing directions. Let $H(z)$ be the resolvent of the fixed restriction to $W$, extended by zero on its orthogonal complement, and $C(z)=(zI-Q)^{-1}$. Then $R=H+VCV^{\mathsf T}$.

Define diagonal matrices $K_r=V^{\mathsf T}E_r V$ and put $M_{rs}=V^{\mathsf T}E_s H E_r V$. For any remaining candidate $Q'$ with resolvent $C'$, equality of ordinary decks implies, identically in $z$,
```math
 2\mathop{\mathrm{tr}}((C'-C)M_{rs})+
 \mathop{\mathrm{tr}}(K_r C' K_s C'-K_r C K_s C)=0 .
```
Expand the trace formula in Section 1 and use transpose symmetry for the two identical mixed terms. The matrices $K_r$ are diagonal by disjointness of the blocks. The equations are necessary, not a characterization of deck equality. This general version tests any allowed change, whether or not the two quotient matrices are related by signs.

If $Q'=D Q D$ for a diagonal sign matrix $D$ with entries $\sigma_i$, then $C'=D C D$. The quadratic term vanishes because the $K_r$ commute with $D$ and $D^2=I$. The remaining test, after discarding a common nonzero scalar, is
```math
 \sum_{i\lt j:\ \sigma_i\ne\sigma_j} C_{ij}(z)
       \bigl((M_{rs})_{ij}(z)+(M_{rs})_{ji}(z)\bigr)=0 .
```
In particular, in corank two any genuine candidate switch changes the only off-diagonal entry of $Q$ to its negative and has this form. The off-diagonal resolvent entry is nonzero, by its leading coefficient $Q_{12}/z^2$. So the graph is reconstructible if for some pair of degrees the displayed symmetrized contrast of $M_{rs}$ is not identically zero. It suffices to test a nonzero Laurent coefficient. The criterion does not require the degrees to distinguish the two sign halves. If every degree projection preserves both $W$ and its orthogonal complement, all mixed contrasts vanish; this test then cannot distinguish sign conjugates.

## 3. Why this is stronger than degree-pair edge counts as a detector

Here is an example for the deck invariant itself; no generation claim about its rooted lattice is needed. Take two blocks, each having four vertices numbered $1,2,3,4$ locally, with signs $(+,+,-,-)$. Within the blocks add no edges. Between them join equal signs in the first graph and unequal signs in the second. Add a common exterior vertex $x$ adjacent to vertices $1$ and $3$ in both blocks. In each block add two private exterior vertices adjacent, respectively, to $1,4$ and to $2,4$. There are no other edges.

In either block the degree-$`4`$ vertices are $1,4$ and the degree-$`3`$ vertices are $2,3$. For each degree and each block, the two signs cancel. Therefore changing the checkerboard does not change any degree-pair edge count. The span of the two sign vectors is invariant: the exterior rows annihilate both, and the two off-diagonal entries of the restricted matrix are both $2$ or both $-2$, with zero diagonal. On its orthogonal complement the two adjacencies are identical. In particular the squares of the adjacencies are identical, as are the diagonals of all powers (the sign spans have disjoint supports and the two restrictions differ by sign conjugation).

In $F_{44}$, the coefficient at $z^{-5}$ changes by $-4$ from the equal-sign graph to the unequal-sign graph. To see this, expand $R=z^{-1}I+z^{-2}A+z^{-3}A^2+z^{-4}A^3+\cdots$. Diagonal contributions do not change. On distinct vertices the coefficient in question is $2 A_{uv}(A^2)_{uv}$. Only cross-block entries change, and among the four unordered cross pairs of degree-$`4`$ vertices only the pair of two local $1$ vertices has a common neighbor, namely $x$. That pair loses its edge. It contributes $-2$ for each order in the trace. Thus the ordinary decks differ, even though degree-pair edge counts see no change. This is not a counterexample to any graph reconstruction statement.

## Sources and audit

The input is Tutte's ordinary-deck characteristic-polynomial theorem, as discussed by [Lv, Wang, Wang and Zhang, *The spectral reconstruction problem revisited*](https://doi.org/10.1016/j.laa.2025.09.020), together with Jacobi's classical minor identity and the earlier degree-tag and lattice notes linked above. [Godsil and McKay](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) provide classical cospectral switching context; [Lu](https://arxiv.org/abs/2611.01838) studies pointed moment lattice saturation and switching ambiguity. The present step concerns an aggregate second-order degree-resolvent invariant and its contrast against the fixed orthogonal restriction. It does not claim that prior work cannot imply these formulas. The written audit checked the ordered versus unordered factors, rational identities at poles, complement labels, the mixed-trace transpose, and the example's ordered-pair coefficient. No code or numerical verification is needed for the identities.
