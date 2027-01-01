# Kelly–Ulam reconstruction conjecture: spectral-width and balanced-change certificates

**Structural partial theorem.** A finite simple graph on at least three vertices is reconstructible if the spectrum on the orthogonal complement of its all-ones walk space has diameter less than $`2\sqrt{n/(n-1)}`$, where $`n`$ is its order. There is no bound on the dimension of this complement and no simple-spectrum hypothesis. More general leverage and equal-sum criteria are given below. This is not the unrestricted conjecture. The [partial Lean proof](FORMALIZATION.md) checks the switching step. The full reconstruction argument has a direct written audit only. No independent review or priority claim.

## 1. Deck alignment and the known walk space

Write $`A`$ for adjacency, $`\mathbf 1`$ for the all-ones vector, and $`W`$ for the matrix with columns $`\mathbf 1,A\mathbf1,\dots,A^{n-1}\mathbf1`$. Let $`M`$ be their span and $`K=M^\perp`$. These are invariant under $`A`$; invariance of $`M`$ follows from Cayley–Hamilton, then symmetry gives invariance of $`K`$.

Tutte’s characteristic-polynomial reconstruction theorem applies to the full ordinary vertex deck (and to the complement via the complemented ordinary deck). Thus the characteristic polynomials of $`G,\bar G`$ are determined, and each paired polynomial of $`G-v,\bar G-v`$ is known on that card occurrence. This does not assume reconstruction from the polynomial deck alone. One can recover all walk-coordinate columns aligned to the deleted vertex labels as follows, a resolvent version of the rooted walk reconstruction of Godsil–McKay.

Let $`R=(zI-A)^{-1}`$, $`c=\mathbf1^\top R\mathbf1`$ and $`c_{-i}=\mathbf1^\top(zI-A_{-i})^{-1}\mathbf1`$, using the vector of the respective order in each. The matrix determinant lemma and $`\bar A=J-I-A`$ give $`1+c=(-1)^n p_{\bar G}(-z-1)/p_G(z)`$. The same relation gives $`c_{-i}`$ from the paired card polynomials, and Cramer’s rule gives $`R_{ii}=p_{G-i}(z)/p_G(z)`$. The block inverse identity yields

```math
((R\mathbf1)_i)^2=R_{ii}(c-c_{-i}).
```

Indeed deleting $`i`$ subtracts the rank-one term $`R_{\cdot i}R_{i\cdot}/R_{ii}`$ from the complementary principal block of $`R`$; expanding the all-ones sum gives the displayed square. There are at most two rational square roots, and the one with leading Laurent term $`1/z`$ is unique. Its expansion gives every $`(A^j\mathbf1)_i`$. In particular it gives both $`W`$ and the action of $`A`$ on $`M`$, including $`A^n\mathbf1`$ when needed. This uses card occurrences, not a consistent isomorphism between the graphs inside different cards.

For any deck mate $`A'`$ relabel by a matching of card occurrences. Then $`A'`$ acts identically to $`A`$ on $`M`$ and the full characteristic polynomials agree. Their spectra on $`K`$ therefore agree, including multiplicities. Put $`\delta=\max\mathop{\mathrm{spec}}(A|_K)-\min\mathop{\mathrm{spec}}(A|_K)`$ (zero for the empty complement). It is deck determined. Let $`D=A'-A`$. Then $`D`$ vanishes on $`M`$, has image in $`K`$, and

```math
\|D\|_{\rm op}\le\delta.
```

For the bound, both restrictions to $`K`$ lie between the same scalar lower and upper spectral bounds in Loewner order. Subtract them and use symmetry. All diagonal entries of $`D`$ are zero, its other entries lie in $`\{-1,0,1\}`$, and $`D\mathbf1=0`$.

## 2. When the spectral width is below two

If $`\delta<2`$, every nonzero row of $`D`$ has exactly two nonzero entries: their count is even by row balance and is $`\|De_i\|^2\le\delta^2<4`$. Thus the discrepancy graph is a disjoint union of even cycles with alternating signs. A cycle of length divisible by four has positive total sign product, is diagonally sign-similar to an all-positive cycle, and has operator norm two. This is impossible. A cycle of length $`\ell\equiv2\bmod4`$ has negative total sign product; by conjugating with diagonal signs it is an ordinary cycle with one negative wrap edge. Its eigenvalues are $`2\cos((2j+1)\pi/\ell)`$, $`j=0,\dots,\ell-1`$, by an antiperiodic Fourier basis. Because $`\ell`$ is even, its operator norm is $`2\cos(\pi/\ell)`$. Here a discrepancy cycle is simple, so $`\ell\ge6`$. Consequently a nonzero $`D`$ would have $`\|D\|_{\rm op}\ge\sqrt3`$. For $`\delta<\sqrt3`$ there is no discrepancy, yielding a first sufficient bound.

For $`\delta<2`$, even before the final exclusion below, each cycle’s two alternating vertex sets must lie in walk-profile classes. At any changed vertex the row of $`DW=0`$ says that its two discrepancy neighbors have equal rows of $`W`$; iterating by steps of two gives the assertion.

The orthogonal complement to the walk space does more than force a length bound. Suppose some discrepancy cycle remains. Let $`S,T`$ be its two alternating vertex sets, disjoint. The submatrices $`A[S,T]`$ and $`A'[S,T]`$ differ precisely at the cycle edges: each vertex on the cycle has already used both of its discrepancy incidences there. The sign alternation therefore gives identical **labeled** row and column sums for the two binary submatrices.

A binary matrix with no $`2`$-by-$`2`$ checkerboard (the diagonal entries equal one and the off-diagonal entries zero, or the reverse) has all its row supports nested by inclusion. Otherwise two incomparable row supports give a checkerboard. If the row supports are nested, the labeled row and column sums determine the matrix: order the rows by decreasing size, breaking ties arbitrarily because equal-size nested supports coincide. Each column’s ones form an initial segment of its prescribed length. Hence two distinct matrices with these same labeled margins cannot both avoid checkerboards.

A checkerboard in either of the two submatrices uses rows $`u,v\in S`$ and columns $`x,y\in T`$. Define $`s=(e_u-e_v)/\sqrt2`$ and $`t=(e_x-e_y)/\sqrt2`$. The equal-profile argument above puts both vectors in $`K`$, and the disjoint shores give $`s^\top t=0`$. The checkerboard gives $`|s^\top A t|=1`$ (or the analogous formula for $`A'`$). But for the midpoint $`c_0`$ of the extreme non-main eigenvalues, both $`A-c_0 I`$ and $`A'-c_0 I`$ have operator norm at most $`\delta/2`$ on $`K`$, and $`s^\top c_0 I t=0`$. Hence $`1\le\delta/2`$, a contradiction when $`\delta<2`$.

Thus **$`\delta<2`$ by itself certifies ordinary-deck reconstructibility**. The signed-cycle norm bound above is a useful preliminary obstruction but the binary-margin argument eliminates the entire intermediate range. The next step also handles equality at two and a further interval by allowing switches that are graph isomorphisms.

## 2a. Recover isomorphism at width two and beyond

When the width is exactly two, the spectral norm argument still forces every changed row to have exactly two entries. In fact $`\|De_i\|^2\le\delta^2\|P_K e_i\|^2`$, and $`\|P_K e_i\|^2\le1-1/n`$ because $`n^{-1/2}\mathbf1`$ lies in $`M`$. Therefore a changed row of size four is impossible at width two. More generally, size four is excluded whenever $`\delta^2\|P_K e_i\|^2<4`$ for each possible changed vertex.

Here is a switching lemma. Assume $`\delta<\sqrt6`$, and suppose four distinct vertices $`u,v,x,y`$ give a binary checkerboard, with $`u,v`$ having equal walk profiles and $`x,y`$ having equal walk profiles. The associated two-edge switch is simply the permutation swapping $`u`$ and $`v`$ in the full graph. To see this, take the unit vectors $`s=(e_u-e_v)/\sqrt2`$ and $`t=(e_x-e_y)/\sqrt2`$ in $`K`$ and the non-main midpoint $`c_0`$. The checkerboard forces $`|\langle t,(A-c_0 I)s\rangle|=1`$. If any vertex outside the four had different adjacency to $`u`$ and $`v`$, the square of that additional coordinate of $`(A-c_0 I)s`$ would be $`1/2`$. The squared norm would then be at least $`3/2`$, contrary to $`\delta^2/4<3/2`$. Thus all those exterior adjacencies agree, and swapping $`u,v`$ changes exactly the checkerboard at columns $`x,y`$ (and its transpose). Their mutual adjacency is preserved. This permutation fixes each column of $`W`$ and preserves the spectral width, so the lemma continues to apply after any sequence of these switches.

When all changed rows have size two, use the alternating discrepancy cycles already identified. For each one, let $`S,T`$ be its disjoint parity sides. All rows within either side have equal walk profiles. By [Ryser’s interchange theorem](https://doi.org/10.4153/CJM-1957-044-3), the two $`S`$-by-$`T`$ binary submatrices with fixed labeled margins are connected by a sequence of checkerboard switches entirely inside this block. When $`\delta<\sqrt6`$, every such switch is the isomorphism just proved. Different discrepancy cycles have disjoint vertex sets, and the switch sequence in one block changes no outside edge. Thus the two full graphs are isomorphic. This proves reconstructibility under the explicit sufficient bound
$`\delta<\sqrt6,\qquad \delta^2\max_i\|P_K e_i\|^2<4.`$
In particular every graph of order $`n\ge3`$ with $`\delta<2\sqrt{n/(n-1)}`$ is reconstructible (the first strict bound follows from the second, degree-only threshold). This includes width exactly two. The open endpoint is not taken as equality in either strict norm inequality.

A second variant drops the four-entry exclusion. It suffices that $`\delta<\sqrt6`$ and that every admissible discrepancy row is balanced **inside each equal-profile class**, not merely globally. Two directly checkable sufficient hypotheses for this balance are:
- All indicator vectors of equal-profile classes lie in $`M`$, since $`D`$ annihilates $`M`$.
- The walk-profile vectors distinguish pair sums up to their unordered pair of profiles: whenever two disjoint two-vertex sets give equal sums, their multisets of individual profile rows agree. Then $`\|De_i\|^2<6`$ and row balance limit each row to two or four changes. For two entries the profiles must coincide, and for four the pair hypothesis gives the claimed classwise balance.

In either case each off-diagonal class block has unchanged labeled margins, and each induced class has unchanged labeled degrees. Use [Ryser’s interchanges](https://doi.org/10.4153/CJM-1957-044-3) on the off-diagonal class blocks and the classical [simple-graph two-switch theorem](https://doi.org/10.1371/journal.pone.0131300) on the diagonal classes (credited to Petersen there). Every switch, including a diagonal-class switch with four distinct vertices, has the equal-profile row and column pairs required by the switching lemma. Each affects just the intended edges and is an isomorphism. This proves reconstructibility also under the second variant.

## 3. Leverage and finite balanced-sum pruning

Let $`S`$ be any candidate set containing the support vertices of $`D`$; start with all vertices. Write $`K_S=K\cap\mathbb R^S`$ where coordinates outside $`S`$ vanish, let $`P_S`$ be its orthogonal projector, and put $`h_i(S)=\|P_S e_i\|^2`$. Since $`D`$ is symmetric with image in $`K_S`$, it vanishes on the orthogonal complement of $`K_S`$, so

```math
\|De_i\|^2\le\delta^2 h_i(S).
```

For $`i\in S`$, let $`b_i(S)`$ be the least positive size of two disjoint sets of that same size in $`S\setminus\{i\}`$ having equal sums of their rows of $`W`$. Take $`b_i(S)=\infty`$ if none exist. If row $`i`$ changes, its positive and negative entries supply exactly such sets by $`DW=0`$ and row balance. Thus it costs at least $`2b_i(S)`$ in squared row norm. Remove any $`i`$ for which $`\delta^2 h_i(S)<2b_i(S)`$, or for which $`b_i(S)=\infty`$. One may also remove $`i`$ if $`b_i(S)>\min(d_G(i),n-1-d_G(i))`$ because positive and negative entries are additions and deletions of equal size among neighbors and nonneighbors. Repeat, recomputing the subspace and tests. Every removal is certified independent of the unknown mate, so an empty survivor set proves reconstructibility. The tests and the number of rounds are finite; searching for equal sums is not asserted to be polynomial. This works without any rank restriction on $`K`$ or on $`D`$.

## Sources and audit

- [Tutte, All the King's Horses](https://books.google.com/books/about/Graph_Theory_and_Related_Topics.html?id=jujuAAAAMAAJ), and the theorem discussion in [Lv, Wang, Wang and Zhang (2026)](https://doi.org/10.1016/j.laa.2025.09.020), for full ordinary-deck characteristic-polynomial reconstruction. Godsil and McKay, *Spectral conditions for the reconstructibility of a graph*, JCTB 30 (1981), reconstruct the rooted walk data. The rational-square identity above is supplied transparently as a derivation of the known reduction.
- [Wang, Wen and Guo](https://doi.org/10.37236/13610) give separate rooted generalized-spectrum criteria involving an almost-controllable card. [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) study structural reductions of ordinary graph reconstruction. The [reported spectral program](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already uses the non-main space, quadratic-frame obstructions and low-rank checkerboard patterns. Those ideas are not claimed as novelty. The argument here uses a spectral-width bound, binary-margin rigidity, and balanced row differences, allowing arbitrary non-main corank when its hypotheses hold.
- Searched spectral width, non-main spectrum, signed difference cycles, rooted walk data, and equal-profile criteria. No identical spectral-width certificate or unrestricted resolution was verified. This does not establish priority.
- Audit: the norm bound uses absolute operator norm, not eigenvalue-by-eigenvalue pairing of unrelated non-main eigenvectors. Difference-degree is squared row norm because entries are $`-1,0,1`$. A negative length-two cycle is impossible in a simple-graph difference. The wider bands use the strict norm bounds in Section 2a, not strictness of the earlier signed-cycle bounds.
