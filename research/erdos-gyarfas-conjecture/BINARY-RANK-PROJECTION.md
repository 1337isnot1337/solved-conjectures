# Erdős–Gyárfás conjecture: binary rank rules out the all-cubic spanning tie

**Status:** partial structural theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This excludes the all-cubic nonroot version of the spanning tie, not the unrestricted spanning tie or the full conjecture.

## Rank obstruction

Let \(G\) be a minimum-order counterexample among finite simple graphs of minimum degree at least three. Let \(B\) be a bipartite subgraph with classes \(U,Y\) such that **every** vertex of \(U\) has degree three and every vertex of \(Y\) has degree at most three in \(B\), and \(2|U|-1<|G|\). Let \(M\) be the binary matrix with columns indexed by \(U\), rows indexed by \(Y\), and ones at incidences. Then \(M\) has full column rank, its column space \(C\subseteq\mathbf F_2^Y\) contains no coordinate unit vector, and, if \(U\ne\varnothing\),
\[
                       |Y|-|U|\ge2 .
\]
In the equality case \(Y\) has a three-coloring in which the neighborhood of each \(u\in U\) uses all three colors.

**Proof.** An input vector over \(\mathbf F_2\) specifies a set \(W\subseteq U\). If its image is zero, each \(y\) has zero or two neighbors in \(W\), as its degree is at most three. Project each pair into an edge with label \(y\). The graph on \(W\) is simple, since repeated pairs would give a four-cycle in \(G\). Every selected vertex has projected degree three: each of its three original incidences is used. If \(W\) were nonempty, this strictly smaller graph would force a dyadic cycle; expanding its distinct labels gives a simple cycle of double length in \(B\), also dyadic. Thus the kernel is zero.

If the image is a single coordinate unit vector \(e_y\), all other right vertices again yield zero or two selected incidences. At \(y\) there are either one or three selected incidences; discard exactly one, and use the remaining zero or two just as above. Exactly one vertex on the selected left side then has degree two, and all others have degree three. [Ducoffe–Dumitru's one-defect duplication](https://arxiv.org/html/2609.28594v1) puts this within the strict order budget \(2|W|-1\le2|U|-1<|G|\). It forces a dyadic cycle in the projection itself, again impossible by expansion. Therefore no coordinate unit vector belongs to \(C\).

If \(C\) filled its ambient space then it would contain every unit vector. If \(C\) had codimension one, it would have a nonzero defining linear form. Excluding every unit vector forces each coefficient of that form to be one. This would make \(C\) an even-weight space, whereas every column has odd weight three. This proves codimension at least two. For equality, send a coordinate unit vector to its coset in \(\mathbf F_2^Y/C\). These cosets are all nonzero, so they give three available colors. Each column has weight three and maps to zero; the three nonzero summands of such a sum in \(\mathbf F_2^2\) must all be different. This proves the coloring assertion.

## Application to the spanning tie

In [the surviving spanning branch](ODD-CYCLE-TRANSVERSALS.md), \(F\) is a bipartite block with three degree-two ports all in a class \(A\), of order \(h\). Suppose every nonport in \(F\) is cubic (equivalently, the preceding cut block had no degree above three away from the root). Its other class \(B_0\) is entirely cubic. Counting edges on the two sides gives \(3|A|-3=3|B_0|\), so \(|A|=|B_0|+1\). Use \(U=B_0\) and \(Y=A\) in the rank obstruction. The order budget is strict since \(2|B_0|-1<2h-1=|G|\), and both degree assumptions hold. The rank obstruction instead requires \(|A|\ge |B_0|+2\). Contradiction. Thus the spanning tie necessarily has a nonport vertex of degree at least four.

## Audit and scope

The projection uses one edge per label; allowing a right vertex of degree four or higher would spoil the binary parity argument, since even selected incidence could be four and two projected edges could reuse that label inside one lifted cycle. The one-coordinate test uses the order budget and the one-defect duplication; without it, the kernel-only test would not rule out codimension one. This is not an exclusion of general cubic 2-connected counterexamples, only a structural exclusion of the all-cubic nonroot spanning branch (and the stated subgraph criterion). Credit for cycle halving and the duplication comparison belongs to Ducoffe–Dumitru; the exact binary-rank antecedent is identified in the correction below. No priority claim.


## 14:14 UTC: the spanning tie needs at least two high vertices

**Status:** partial, self-audited, not independently reviewed. In the spanning branch above, at least two nonports have degree at least four. This does not exclude the branch with two or more such vertices.

**Prior-art correction.** The earlier attribution in this note missed the exact kernel/unit comparison: MathLab (Chengyi Fang, research sponsor), [*Power-of-two cycles in Petersen covers and sparse graphs*, Dec. 10, 2026, v1](https://hexagonmath.org/pdf/2612.01080v1), Lemma 7.1 and Theorem 7.3, already give it, including the odd-column exclusion at codimension one. The three coset colors also occur in Corollary 6.5. The local-code method below is from their Theorem 7.5. The added step here is to use the odd-word codimension-one argument for the local-code map and apply it with a six-incidence block to the three-port degree equations. No priority claim for that specialization; the cited section does not state it.

### Local-code form with an odd word

In a minimum-order counterexample $G$, take a bipartite subgraph with branch side $X$ and row side $Y$ of degrees at most three. Require $2|X|-1 < |G|$. At each $x$ choose a binary linear code $C_x$ on its incident edges, each nonzero word of weight at least three; the zero-dimensional choice is allowed. Send the direct sum of these codes to $\mathbf F_2^Y$ by taking the parity of selected incidences at each row.

This map is injective and its image has no coordinate unit vector. Indeed, take a nonzero preimage of zero or of a unit. Select its indicated edges. Each used branch vertex has degree at least three; each row has zero or two selected incidences, except possibly the unit row. At that row discard one selected edge so it too has zero or two. Replace every two-incidence row by the edge between its selected neighbors. The projection is simple since a repeated pair would give a four-cycle in $G$, and each retained label is used once. Simple cycles lift to simple cycles of twice the length. The projected graph is nonempty; all degrees are at least three except possibly one degree-two vertex, so if needed glue two copies there. This gives a smaller dyadic-free graph with minimum degree three, impossible.

If any local code has an odd-weight word, its image also has odd weight: total row parity equals total selected edge parity. A codimension-one image missing every unit vector would be the even-weight hyperplane. Therefore in this case $\sum_{x\in X}\dim C_x \le |Y|-2$.

### Apply to the unique possible high vertex

Write $a=|A|$, $b=|B_0|$ with the three degree-two ports in $A$, and suppose only $z$ is high. Counting degrees modulo three gives $d(z)=3s$ for an integer $s\ge2$. Put the side containing $z$ on the branch side and omit ports if on that side. Every other included branch vertex is cubic; use the three-bit repetition code there. Rows have degree at most three and the order budget is strict since the branch side is smaller than $h$.

At $z$, partition its $3s$ incidences into $\lfloor s/2\rfloor$ blocks of size six and, if needed, one block of size three. On each six use the kernel of the binary three-row matrix with columns $001,010,011,100,101,110$. Its rank is three and distinct nonzero columns ensure minimum distance at least three. The first three columns sum to zero, giving an odd-weight word. On the possible three use repetition. Thus the local dimension at $z$ is $s+\lfloor s/2\rfloor$.

- If $z\in A$, the degree identity is $3b=3a-6+(3s-3)$, hence $b=a+s-3$. There are $a-4$ cubic branch vertices. The row dimension minus the domain dimension is $b-(a-4+s+\lfloor s/2\rfloor)=1-\lfloor s/2\rfloor \le 0$.
- If $z\in B_0$, then $3a-6=3b+(3s-3)$, hence $a=b+s+1$. There are $b-1$ cubic branch vertices. The codimension forced by injectivity is $a-(b-1+s+\lfloor s/2\rfloor)=2-\lfloor s/2\rfloor \le 1$.

Each contradicts the bound of two. In particular the second orientation at $d(z)=6$ uses the odd word; a dimension check alone would not cover that boundary. The all-cubic case was excluded above, so one high vertex cannot suffice.

The proof uses no row of degree above three. If high nonports occur in both classes neither orientation has that property, and one cannot simply split a high row into labels: a projected simple cycle may lift through the same original vertex twice. The next question is whether one can prune the mixed-color configuration without losing the local-code dimension margin.
