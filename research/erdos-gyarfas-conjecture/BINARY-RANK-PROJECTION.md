# Erdős–Gyárfás conjecture: binary rank rules out the spanning tie

**Status:** partial structural theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). The 15:14 argument at the end rules out the entire spanning tie and a bipartite minimum counterexample, not the full conjecture. Earlier restricted statements are retained as the derivation record.

## Rank obstruction

Let $`G`$ be a minimum-order counterexample among finite simple graphs of minimum degree at least three. Let $`B`$ be a bipartite subgraph with classes $`U,Y`$ such that **every** vertex of $`U`$ has degree three and every vertex of $`Y`$ has degree at most three in $`B`$, and $`2|U|-1<|G|`$. Let $`M`$ be the binary matrix with columns indexed by $`U`$, rows indexed by $`Y`$, and ones at incidences. Then $`M`$ has full column rank, its column space $`C\subseteq\mathbf F_2^Y`$ contains no coordinate unit vector, and, if $`U\ne\varnothing`$,
```math
                       |Y|-|U|\ge2 .
```
In the equality case $`Y`$ has a three-coloring in which the neighborhood of each $`u\in U`$ uses all three colors.

**Proof.** An input vector over $`\mathbf F_2`$ specifies a set $`W\subseteq U`$. If its image is zero, each $`y`$ has zero or two neighbors in $`W`$, as its degree is at most three. Project each pair into an edge with label $`y`$. The graph on $`W`$ is simple, since repeated pairs would give a four-cycle in $`G`$. Every selected vertex has projected degree three: each of its three original incidences is used. If $`W`$ were nonempty, this strictly smaller graph would force a dyadic cycle; expanding its distinct labels gives a simple cycle of double length in $`B`$, also dyadic. Thus the kernel is zero.

If the image is a single coordinate unit vector $`e_y`$, all other right vertices again yield zero or two selected incidences. At $`y`$ there are either one or three selected incidences; discard exactly one, and use the remaining zero or two just as above. Exactly one vertex on the selected left side then has degree two, and all others have degree three. [Ducoffe–Dumitru's one-defect duplication](https://arxiv.org/html/2609.28594v1) puts this within the strict order budget $`2|W|-1\le2|U|-1<|G|`$. It forces a dyadic cycle in the projection itself, again impossible by expansion. Therefore no coordinate unit vector belongs to $`C`$.

If $`C`$ filled its ambient space then it would contain every unit vector. If $`C`$ had codimension one, it would have a nonzero defining linear form. Excluding every unit vector forces each coefficient of that form to be one. This would make $`C`$ an even-weight space, whereas every column has odd weight three. This proves codimension at least two. For equality, send a coordinate unit vector to its coset in $`\mathbf F_2^Y/C`$. These cosets are all nonzero, so they give three available colors. Each column has weight three and maps to zero; the three nonzero summands of such a sum in $`\mathbf F_2^2`$ must all be different. This proves the coloring assertion.

## Application to the spanning tie

In [the surviving spanning branch](ODD-CYCLE-TRANSVERSALS.md), $`F`$ is a bipartite block with three degree-two ports all in a class $`A`$, of order $`h`$. Suppose every nonport in $`F`$ is cubic (equivalently, the preceding cut block had no degree above three away from the root). Its other class $`B_0`$ is entirely cubic. Counting edges on the two sides gives $`3|A|-3=3|B_0|`$, so $`|A|=|B_0|+1`$. Use $`U=B_0`$ and $`Y=A`$ in the rank obstruction. The order budget is strict since $`2|B_0|-1<2h-1=|G|`$, and both degree assumptions hold. The rank obstruction instead requires $`|A|\ge |B_0|+2`$. Contradiction. Thus the spanning tie necessarily has a nonport vertex of degree at least four.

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

- If $z\in A$, the degree identity is $3b=3a-3+(3s-3)$, hence $b=a+s-2$. There are $a-4$ cubic branch vertices. The row dimension minus the domain dimension is $b-(a-4+s+\lfloor s/2\rfloor)=2-\lfloor s/2\rfloor \le 1$.
- If $z\in B_0$, then $3a-3=3b+(3s-3)$, hence $a=b+s$. There are $b-1$ cubic branch vertices. The codimension forced by injectivity is $a-(b-1+s+\lfloor s/2\rfloor)=1-\lfloor s/2\rfloor \le 0$.

Each contradicts the bound of two. In particular the first orientation at $d(z)=6$ uses the odd word; a dimension check alone would not cover that boundary. The all-cubic case was excluded above, so one high vertex cannot suffice.

The proof uses no row of degree above three. If high nonports occur in both classes neither orientation has that property, and one cannot simply split a high row into labels: a projected simple cycle may lift through the same original vertex twice. The next question is whether one can prune the mixed-color configuration without losing the local-code dimension margin.


## 14:26 UTC: two high vertices must lie in opposite classes and have degree at least five

**Partial; self-audited, independently unreviewed.** The 14:14 calculation above is corrected in place: three degree-two ports contribute six, i.e. a deficit of **three** from cubic, not six. This exchanges which orientation needs the odd-word step at degree six; the conclusion is unchanged. The new result concerns precisely two high nonports, not all mixed cases.

### Four incidences, allowing all triples

Under the same strict order budget and subcubic-row hypothesis, fix the local codes at all branch vertices except a single degree-four vertex $z$. Take the quotient of the row space by the image of this background map. The image is injective and misses all coordinate units by the projection argument, so all row cosets are nonzero. In fact the quotient must have dimension at least four.

To see this, write $v_1,v_2,v_3,v_4$ for the cosets of the four distinct row neighbors of $z$. Any triple of these represents the additional selection using those three edges at $z$. Its sum can neither be zero nor equal any row coset: either equality would produce a nonzero kernel or unit preimage after adding that single weight-three word as a local repetition generator. Thus no two $v_i$ coincide (a triple containing both would sum to the third), and no triple sums to zero. If the quotient has dimension at most three, $v_1,v_2,v_3$ must be a basis; the fourth can only be $v_1+v_2+v_3$, since zero, basis vectors, and pair sums are forbidden. But the sum of the first triple then equals a row coset. This contradiction uses separate valid linear maps for separate triples, not a nonexistent two-dimensional binary distance-three code on four coordinates.

### The two-high application

Let $p,q$ denote the degrees of the two high vertices when they are in opposite classes $A,B_0$, respectively. All other nonports are cubic. No two high vertices can be adjacent in $G$: deleting their common edge would preserve minimum degree three and decrease size at the same order. No port touches a high vertex, by the preceding odd-cycle-transversal checkpoint. The degree identity gives $a=b+1+(q-p)/3$.

* If $p=4$, truncate the high row in $A$ by dropping one neighbor from the branch side $B_0$. The dropped vertex is cubic. The background of cubic branch vertices has dimension $b-2$. Either $q=4$, with quotient dimension $a-(b-2)=3$ (impossible by the all-triples lemma), or $q=4+3t$ with $t\ge1$. Use the seven-coordinate Hamming code (kernel of the three-row matrix with all nonzero binary triples as columns) and $t-1$ repetition triples. Its dimension is $t+3$ and it has an odd word. This gives row dimension minus domain dimension at most zero, since $a=b+1+t$.
* If $q=4$ and $p=4+3t$ with $t\ge1$, truncate the high row in $B_0$ in the same way, now dropping a cubic nonport in $A$. The three ports are omitted from the branch side as well. The cubic background dimension is $a-5$. The same code of dimension $t+3$ leaves row dimension minus domain dimension at most one, since $b=a+t-1$. The odd word excludes that boundary.

If both high vertices are on one side, put that side on the branch side, omitting any ports. Their degrees sum to a multiple of three by degree balance. For each degree $d\ge5$, the following codes give dimension strictly above $d/3$ and have an odd word: start at degree five, six or seven in the corresponding residue class and add repetition triples. At degree five use generators $11100,00111$ (dimension two); at six and seven use the codes above (dimensions three and four). At degree four a single weight-three generator has dimension one. If one high degree is four, the other is $5$ modulo three; at degree eight improve the degree-five-plus-three construction by using the seven-coordinate Hamming code with a zero appended, and add repetition triples for higher degrees in that residue class.

For the branch side $A$, the total degree of nonports is $3b-6$; for the branch side $B_0$, its total degree is $3a-3$. Consequently a total code-dimension surplus of at least one over one third of the participating degree sum leaves codimension at most one in either orientation. If both high degrees are at least five, their joint surplus is a positive integer (their degrees sum to a multiple of three). If one degree is four and the other at least eight, their joint surplus is again at least one. Two fours on the same side are excluded by the degree sum modulo three. Only degrees four and five remain: ignoring the four-vertex in the background gives quotient dimension three with $A$ as branch side or two with $B_0$ as branch side, by using the dimension-two code at degree five and one dimension at each cubic vertex. Both contradict the all-triples lemma.

This proves the asserted restriction. The projection never splits a high row into repeated labels. Attribution: MathLab, Dec. 10 v1, Theorem 7.5 gives the local-code comparison and the five- and seven-coordinate codes; the all-triples quotient obstruction above uses admissible local choices separately. I did not find it in that theorem or the neighboring inverse-code discussion. No priority claim.


## 14:38 UTC: the three-port spanning case needs at least three high nonports

**Partial; self-audited, not independently reviewed.** This strengthens the preceding exactly-two restriction to an exclusion for all degrees. It does not close the three-port case or the conjecture. Here a high vertex has degree at least four in $F$.

### Full neighborhood independence

Take the same bipartite projection with all rows of degree at most three and $2|X|-1 < |G|$. Fix the admissible local codes at all branch vertices except $z$, which has $d\ge3$ incident edges in the retained bipartite graph. Let $Q$ be the row space modulo the image of this background code map. Then the $d$ row-unit cosets at the neighbors of $z$ are linearly independent in $Q$; in particular $\dim Q\ge d$.

Each row coset is nonzero by the unit test. The sum on any subset $T$ of at least three neighbors is neither zero nor a row coset. To prove this, choose the one-dimensional code generated by exactly the edge set $zT$ at $z$ and apply the kernel and unit tests with the background codes unchanged. The nonzero coordinate at $z$ ensures a nonzero input. This can be done separately for every $T$, and the quotient always uses only the fixed background. Finally, if two neighbor cosets coincide, use any third neighbor: the sum of that triple equals the third row coset, also impossible. Thus no sum on a nonempty subset is zero, which is the claimed independence. In the independent set's span every row coset has coordinate weight one or two, since zero and all weights at least three are forbidden.

### Opposite sides: incompatible inequalities

Suppose the only high vertices are $z_A$ in $A$ and $z_B$ in $B_0$, of degrees $p,q$ respectively, and write $a=|A|$, $b=|B_0|$. The three degree-two ports are in $A$. The exact degree identity is $a=b+1+(q-p)/3$. The high vertices are nonadjacent by edge minimality. Ports are not adjacent to either high vertex, by the [spanning-transversal analysis](ODD-CYCLE-TRANSVERSALS.md).

* Use $B_0$ as the branch side, deleting $p-3$ neighbors of the high row $z_A$ from that side. These neighbors are all cubic and do not include $z_B$. Keep every row in $A$. All remaining ordinary branch vertices are still cubic because only other branch vertices were removed. The three-bit repetition codes at those $b-p+2$ vertices give an injective background. The $q$ neighbors of $z_B$ are untouched. The independence bound requires $q \le a-(b-p+2)=(2p+q)/3-1$, hence $p-q\ge3/2$ (in fact $p-q\ge3$ by degree balance).
* Use $A$ as the branch side, omitting its three ports and deleting $q-3$ cubic neighbors of row $z_B$. These deletions are disjoint from the ports and do not include $z_A$. Keep every row in $B_0$. The cubic background has $a-q-1$ vertices. The $p$ neighbors of $z_A$ are untouched, so independence now requires $p\le b-(a-q-1)=(2q+p)/3$, hence $p\le q$.

Both orientations have subcubic rows and strict comparison budget, since the branch side alone lies in a proper subset of one block of order $h$ and $|G|=2h-1$. Each can be run independently on the same underlying graph. The inequalities are incompatible. Two high vertices on the same side were excluded in the preceding checkpoint; zero and one were excluded above. Therefore at least three high nonports are necessary.

### Limit and attribution

Projection and the fixed-local-code comparison are from [MathLab, Dec. 10 v1, Lemma 7.1 and Theorem 7.5](https://hexagonmath.org/pdf/2612.01080v1), with the strict one-defect comparison as above. The neighborhood-independence step varies one admissible repetition word at a time, rather than assuming that their span is a distance-three local code. I did not identify this two-orientation exclusion in that source; no priority claim. If there are multiple high rows, trimming their neighborhoods can cost more ordinary branch vertices. If multiple high branch vertices are kept, separate neighborhood independence does not imply independence of their union: a relation may use one or two edges at a vertex and thus need not correspond to an admissible selection.


## 14:50 UTC: restrictions with exactly three high nonports

**Partial, self-audited, independently unreviewed.** If the three-port spanning tie has exactly three high nonports, then both color classes contain one. If two are in the port class $A$, both of those have degree at least eight. If two are in $B_0$ and the smaller degree there is four through seven, the single degree in $A$ is exactly the sum of those two degrees minus three, and the two vertices in $B_0$ have disjoint neighborhoods.

For a vertex of degree $d$, let $c(d)$ be the dimension of the local code obtained at degrees four through seven by the choices above ($1,2,3,4$), extended for degrees at least eight by taking a base of five, six or seven in the corresponding residue class and adding repetition triples. Thus $\sigma(d)=c(d)-d/3\ge -1/3$ for all $d\ge4$. At degree four use weight-three repetition, not a four-edge word as the fixed code. Variable selections below can use any number of retained incident edges at least three.

### Three on the same side

Put that side on the branch side and use neighborhood independence at the largest degree $p$, fixing local codes at the other high degrees $q,r$. The sum of degrees on the branch side after omitting any ports is $3b-6$ for branch side $A$, or $3a-3$ for branch side $B_0$. Relative to one third of this degree sum, the two fixed codes add $\sigma(q)+\sigma(r)$ and requiring all $p$ independent cosets instead of a fixed code adds $2p/3$. Hence the quotient bound requires
```math
2p/3+\sigma(q)+\sigma(r)\le 2
```
on branch side $A$ (and at most one on branch side $B_0$). The left hand side is at least two, and is greater than two if $p\ge5$. Only three fours in $A$ survive this first comparison.

In that remaining case $a=b$. Take the quotient $Q$ by the image of the $a-6$ ordinary cubic branch columns in $A$ (ports and all three high vertices are omitted in this background). Then $\dim Q=6$. Fix one high vertex $z$; its four neighbor cosets span a four-dimensional subspace $Z$ of $Q$. For each of the other two high vertices, take the set of images in $Q/Z$ of all its three-edge and four-edge choices. These two sets contain no zero and are disjoint: for any one choice at each, adjoining the chosen words to the background gives an injective map, and the four cosets at $z$ remain independent modulo the enlarged image. Thus the chosen pair is independent modulo $Z$. Each of the two sets has size at least two. Indeed if the image of the total four-edge choice equals the image of every triple, then all four individual incidence images vanish modulo $Z$, making the total image zero. But a two-dimensional binary space has only three nonzero vectors. This excludes the last same-side case. It does not assume the two neighborhoods are disjoint or that unions of neighborhood bases are independent.

### Two on the port side

Let the two high degrees in $A$ be $p\ge r$ and the lone high degree in $B_0$ be $q$. The identity is $a-b=2+(q-p-r)/3$. As before, trim high rows by removing excess cubic neighbors on the branch side, keeping all rows. Ports and high branch vertices cannot neighbor any high row; the available cubic neighbors are therefore sufficient. Trimming two high rows costs at most the sum of their excesses: do one row then the other, counting a previously removed common neighbor only once.

With branch side $A$ remove $q-3$ cubic neighbors, and omit the ports. There are $a-q-2$ cubic background columns. Fix the local code of dimension $c(r)$ and use neighborhood independence at degree $p$. With branch side $B_0$, remove at most $p+r-6$ cubic neighbors, leaving at least $b+5-p-r$ cubic background columns; use neighborhood independence at degree $q$. The inequalities are
```math
p+c(r)\le (p+r+2q)/3,\qquad q\le (2p+2r+q)/3-3.
```
Since $p+r-q$ is a multiple of three, these give $6\le p+r-q\le 3(r-c(r))/2$. For $4\le r\le7$ the upper bound is $9/2$, a contradiction.

### Two on the other side

Let $q\ge r$ be the high degrees in $B_0$ and $p$ the high degree in $A$. Now $a-b=(q+r-p)/3$. Branch side $B_0$ keeps $b-p+1$ cubic vertices after trimming, uses dimension $c(r)$ and neighborhood independence at degree $q$. Branch side $A$ keeps at least $a+2-q-r$ cubic vertices after omitting the ports and trimming both high rows; use neighborhood independence at degree $p$. This gives
```math
q+c(r)\le(q+r+2p)/3-1,\qquad p\le(p+2q+2r)/3-2 .
```
Thus $3\le q+r-p\le 3(r-c(r)-1)/2$. For $4\le r\le7$ both ends equal three. If the two high rows in $B_0$ shared a neighbor, it would be cubic and a nonport. Removing it first counts toward both excesses, increasing the cubic background bound in the second inequality by one. Then $q+r-p\ge9/2$, impossible in the equality case. This proves the claimed disjointness.

In every comparison the strict order budget is unchanged, and trimming vertices on one branch side does not remove edges from other retained vertices on that side. The mixed-color inequalities still admit degree tuples; satisfying them is not evidence of an actual counterexample. The method builds on MathLab's fixed local-code projection in Dec. 10 v1, Section 7, cited above. The quotient-packing step and the three-high degree restrictions were not found in that section or the targeted search; no priority claim.


## 15:02 UTC: the three-port spanning case needs at least four high nonports

**Partial, self-audited, independently unreviewed.** Both mixed placements of exactly three high nonports are impossible, without degree caps or assumptions about shared neighborhoods. The earlier same-side exclusion completes the exactly-three case. The full Erdős–Gyárfás conjecture is not resolved.

### Joint quotient bound for two variable vertices

Use the setting of the full neighborhood independence lemma above. Fix admissible local codes everywhere except two branch vertices $x,y$ of retained degrees $d_x,d_y\ge3$. Let $Q$ be the quotient by the injective fixed background image. Then
```math
\dim Q\ge d_x+d_y-2.
```
Indeed, the neighbor row cosets at $x$ span a $d_x$-dimensional subspace $Z$ of $Q$, by the independence lemma with the code at $y$ set to zero. Send the $d_y$ individual incidences at $y$ to their row cosets in $Q/Z$. Every nonzero vector in the kernel of this map has weight at most two. If a subset of at least three incidences mapped to zero, use its indicator as a single local generator at $y$. Its image in $Q$ cannot be zero by injectivity. Thus its image is a nonzero vector of $Z$, which would kill at least one independence relation of the $d_x$ neighbor cosets after quotienting by this enlarged background. This contradicts the full neighborhood independence lemma with that generator fixed at $y$. A binary linear space all of whose vectors have weight at most two has dimension at most two: projection onto some information coordinates is surjective, so a space of dimension $k$ contains a vector with ones in all $k$ information coordinates. The map to $Q/Z$ therefore has rank at least $d_y-2$. This argument allows shared row neighbors and never projects two edges with the same label.

### Mixed placements

The branch-side sizes and exact degree identities are those audited in the 14:50 entry. To calculate the joint bound, take only the ordinary cubic columns as the fixed background; the earlier $c(r)$ code is now replaced by the joint quotient argument.

* Two high degrees $p,r$ in $A$, one $q$ in $B_0$: with branch side $A$, trim the $q$-row to three, keep every row, and omit the three ports. The cubic background has $a-q-2$ columns and neither high branch loses an edge. The dimension of $Q$ is $b-(a-q-2)=(p+r+2q)/3$. Therefore $p+r-2\le(p+r+2q)/3$, or $p+r-q\le3$. In the other orientation the one-variable inequality already gave $p+r-q\ge 9/2$ (at least six by degree balance). Contradiction.
* Two high degrees $q,r$ in $B_0$, one $p$ in $A$: with branch side $B_0$, trim the $p$-row to three and retain the $b-p+1$ ordinary cubic columns. The quotient has dimension $a-(b-p+1)=(q+r+2p)/3-1$. Therefore $q+r-2\le(q+r+2p)/3-1$, or $q+r-p\le3/2$. In the other orientation the one-variable bound gave $q+r-p\ge3$. Contradiction.

Trimmed neighbors are cubic nonports (the high vertices are independent by size minimality and the ports have only cubic neighbors). Both branch directions keep a strict order budget. The four-high conclusion is a necessary condition only. For three or more variable branch vertices, the two-variable argument does not establish that the rank losses add: a relation can use one or two incidences in one block while using many in others. That is the next gap.

Attribution: [MathLab, Dec. 10 v1, §7](https://hexagonmath.org/pdf/2612.01080v1) supplies the fixed-code comparison. The variable-generator quotient argument and its two-trimming application are the additions in this note; they were not found in the cited section or the targeted source search. No priority claim.


## 15:14 UTC: a polynomial rank bound closes the spanning tie

**Partial structural theorem, self-audited and not independently reviewed.** A lexicographically minimum unrestricted counterexample is not bipartite; if it has a cut vertex, deleting any one edge of either cut block leaves a nonbipartite graph. Neither assertion proves that a minimum counterexample is 2-connected, or excludes the remaining nonbipartite cases.

### All variable neighborhoods at once

Use the preceding projection setting: the right rows are subcubic and the left, or branch, side consists of ordinary vertices with fixed admissible local codes, and $m\ge1$ variable vertices with retained degrees $d_1,\ldots,d_m\ge3$. Allow a zero fixed code where desired. The quotient $Q$ by the fixed background image has dimension at least
```math
\dim Q\ge \sum_{i=1}^m d_i-2(m-1).
```
To prove this, distinguish variable vertex 1. Its neighbor row cosets in $Q$ are independent by the 14:38 lemma (take zero codes at the other variable vertices), and span $Z$ of dimension $d_1$. Map the binary incidence choices at vertices $2,\ldots,m$ to $Q/Z$. Call its kernel $K$. Every nonzero point of $K$ has some block of weight one or two. Otherwise fix the single chosen word as a local generator at each nonempty block, with no generator at empty blocks. These are admissible since each nonempty block has weight at least three. The simultaneous sum in $Q$ lies in $Z$. If it is zero, the enlarged background map is not injective. If it is nonzero, it kills a nontrivial linear combination of the first neighborhood in the quotient by that enlarged image, contrary to full neighborhood independence. Hence neither is possible.

For a block of binary variables $u$ define the quadratic $f(u)=1+\sum_j u_j+\sum_{j<k}u_ju_k$ over $\mathbf F_2$. It equals one at zero and vanishes on weights one and two, since at weight two the linear sum is zero and the quadratic sum is one. Thus the product of the $m-1$ block quadratics restricts on $K$ to the indicator of its zero. If $k=\dim K>2(m-1)$, substitute a linear parametrization of $K$ by $\mathbf F_2^k$. This gives a polynomial of degree strictly below $k$ with odd sum on $\mathbf F_2^k$, impossible: each monomial omits some variable and its two contributions for that variable cancel. Consequently $k\le2(m-1)$. Rank-nullity in $Q/Z$ proves the claim, including the empty product when $m=1$. This is a parity-counting argument of Chevalley–Warning type with the count proved directly; it does not assume the neighborhoods are disjoint.

### Order budget without a balance hypothesis

For a bipartite subgraph of $G$ with left side at most $a$ and $b\ge1$ rows, $a+b\le|G|$. At any nonzero kernel or unit preimage of an admissible local-code map, the selected left support size is at most $\lfloor(2b+1)/3\rfloor$: there are at least three selected edges per used vertex and at most two per row except for at most one row with three. If $a\le b$, duplication of at most $a$ vertices with one identification uses at most $2a-1<a+b$ vertices. If $a>b$, the analogous order bound is at most $2\lfloor(2b+1)/3\rfloor-1\le2b-1<a+b$. The kernel case needs no duplication, so is smaller as well. The row labels remain distinct on every lifted cycle. Thus both orientations of the projection and their quotient bounds are valid even for a large or unbalanced bipartite subgraph. The incidence bound is also in MathLab's Lemma 7.1.

### Exclude bipartite subgraphs with at most three ports under the stated adjacency assumptions

Let a nonempty bipartite subgraph $F$ have minimum degree at least two, at most three degree-two vertices (ports), and no edge joining a high vertex (degree at least four) to another high vertex or a port. Write $a,b$ for its class sizes, $P_A,P_B$ for the port counts, $s,t$ for the high counts, and $E_A,E_B$ for the total excess degrees above three at high vertices in the two classes. In particular $3a-P_A+E_A=3b-P_B+E_B$.

If $s>0$, use class $A$ as branch side and omit its ports. Make every row subcubic by removing at most $E_B$ neighboring cubic branch vertices in total; each removal counts for all affected rows. All high branch vertices retain all their incident edges. At least $a-P_A-s-E_B$ cubic vertices remain (the lower bound need not be positive); use repetition codes at all of them. The quotient dimension is at most $b-a+P_A+s+E_B$. The joint bound gives at least $3s+E_A-2(s-1)=s+E_A+2$. The corresponding implication in the other direction holds when $t>0$. Substituting the degree identity yields
```math
2(E_A-E_B)\le 2P_A+P_B-6\quad(s>0),\qquad
2(E_B-E_A)\le P_A+2P_B-6\quad(t>0).
```
If both classes have high vertices, adding forces $P_A+P_B\ge4$. If just one does, its excess is positive and its right-hand side is nonpositive since $P_A+P_B\le3$. Both are contradictions.

If neither side has high vertices, each side has a cubic vertex: otherwise one class consists of at most three ports. It must have at least three vertices to support any cubic vertex on the opposite side. In that case all three would be ports, the opposite side has only cubic vertices, and their minimum incident requirements force two cubic vertices with the same three neighbors, yielding a four-cycle. If both sides consist entirely of ports they contain at least four vertices by minimum degree two. Thus both repetition-code domains are nonzero and contain an odd word, so each codimension is at least two by the kernel, unit and odd-word tests. In the two directions their codimensions sum to $P_A+P_B$, again impossible.

Apply this to $G$ itself if bipartite (no ports, high vertices independent by edge minimality). If a cut block $H$ is bipartite, its one port is the root and its two neighbors are cubic by the cut-block results, so the same contradiction applies. Finally if $H-e$ is bipartite for some edge $e$, the preceding [three-defect repair analysis](ODD-CYCLE-TRANSVERSALS.md) reduces to the spanning tie with exactly three ports, all in one class, all their neighbors cubic. High vertices are still independent, so this entire tie is impossible. In particular deleting a cubic nonroot vertex $x$ cannot make $H-x$ bipartite: for any such coloring, assign $x$ the opposite color to the majority of its three neighbors, which would make either $H$ itself or $H-e$ bipartite. Deleting the degree-two root also cannot make the block bipartite, as one can assign a color meeting at least one of its two edges.

Credit: Ducoffe–Dumitru's cut-block structure and MathLab's Dec. 10 v1, §7 binary projection and fixed-code map underlie the proof. The block quadratic bound and the simultaneous two-orientation degree argument are the additions; the targeted prior-art check did not locate this exact unrestricted-minimality conclusion. No priority claim. This concerns minimum order among all counterexamples (then minimum size for high independence), not minimum order restricted to bipartite counterexamples: the projection can yield a nonbipartite graph.


## 15:26 UTC: arbitrary bipartite subgraphs and the four-port boundary

**Partial, self-audited, not independently reviewed.** In a lexicographically minimum unrestricted counterexample $G$, *every* nonempty bipartite subgraph $F$ of minimum degree at least two has at least four degree-two vertices. No high-to-port adjacency assumption is necessary. In particular, every locally maximal cut of $G$ has at least four vertices of cross-degree two. Here locally maximal means that moving any one vertex to the other side does not increase the number of crossing edges. This is not a proof that $G$ cannot exist.

The high vertices in $F$ are independent since each is also high in $G$, and deleting any edge between two high vertices of $G$ would contradict size minimality. In the trimming argument, first omit the ports on the branch side. This cannot create a new high row or increase any row excess. Any row still of degree above three has only cubic neighbors in the remaining branch side: the ports have been omitted and no high-to-high edge exists. Trim its excess using those vertices. Thus the original upper bound of $E_B$ further removals is valid, and any original high row in class $B_0$ adjacent to a port of class $A$ saves at least one further removal from that bound. The same works in the opposite direction. The two inequalities of the 15:14 entry therefore apply without the port adjacency hypothesis, and still give the contradiction at at most three ports. A locally maximal cut has cross-degree at least half the original degree at each vertex (rounding up), so its spanning bipartite graph has minimum degree at least two and the new result applies.

### Exact restrictions at four ports

Keep the notation $A,B_0$, $P_A,P_B,E_A,E_B$ from 15:14, with $P_A+P_B=4$. The degree identity and polynomial rank argument give the following necessary alternatives.

1. **High vertices on both sides.** The two degree inequalities must both be equalities, since their right-hand sides sum to zero. Hence
```math
2(E_A-E_B)=P_A-2,\qquad P_A\in\{0,2,4\}.
```
Any saving of even one cubic column in either trimming would lower its inequality's upper bound by three after multiplication by three, contradicting equality. A high row cannot touch a port because omitting that port saves one removal. Two high rows on the same side cannot share a cubic neighbor, either: if no high row touches a port, remove the shared neighbor first and complete the trimming, counting it toward both excesses. Thus the high vertices have mutually disjoint neighborhoods, as opposite-side neighborhoods are in opposite classes.
2. **High vertices on just one side.** Say only $A$ has high vertices. Then $2E_A\le P_A-2$ and $E_A\ge1$. Therefore $P_A=4$, $E_A=1$: there is exactly one high vertex and it has degree four, in the class of all four ports. The opposite orientation gives the reflected alternative.
3. **No high vertices.** Both sides have a cubic vertex. Otherwise a class containing no cubic vertex is all ports, and has at most four vertices. If the opposite side has no cubic vertex either, the entire graph has at most four vertices, and minimum degree two forces a four-cycle in a bipartite graph. If the opposite side has a cubic vertex, the all-port class has size three or four. There can be at most one cubic vertex in the opposite side since two three-element neighborhoods in a ground set of size at most four overlap in at least two vertices. At size three there is at most one opposite port, so the degree sum on the opposite side is at most five versus six on the all-port side. At size four there are no opposite ports, so the discrepancy is three versus eight. This proves the claim. The odd-word codimension bounds are then at least two in both directions and sum to four. Equating them to two gives $P_A=P_B=2$. Each orientation has the three nonzero coset colors from the rank obstruction.

In particular no high vertex ever touches a port in the four-port boundary, even though this hypothesis was removed from the theorem. These are necessary conditions only, not a classification of actual graphs that realize the boundary. Credit remains with Ducoffe–Dumitru and MathLab for the structural setting and binary projection as above. I did not locate this four-port boundary in the targeted source check; no priority claim.


## 15:38 UTC: four ports require at least one high vertex

**Partial, self-audited, independently unreviewed.** The zero-high alternative of the 15:26 four-port classification cannot occur. The one-high alternative is reduced to a two-defect comparison, and the both-high equality case remains. The argument uses a second projection, not an assertion that the projected graph is a subgraph of the original.

### A transfer observation

The order-budget and degree/trim argument above applies to any finite simple dyadic-free bipartite comparison graph of order at most $|G|$ whose high vertices are independent, regardless of whether it is a subgraph. Independence of high vertices was the only place that required the embedding into $G$ (in order to use edge minimality), and is vacuous in the subcubic applications here. In particular, a subcubic bipartite graph of order at most $|G|$ cannot be dyadic-free with minimum degree at least two and at most three degree-two vertices.

For the second projections below, the new graph is simple (parallel edges would lift to a four-cycle) and dyadic-free, because each edge comes from a distinct suppressed label. Its order is at most $|G|$ and maximum degree at most three. If it has a cycle and total degree deficit from three at most three, peel all vertices of degree at most one. A cycle survives; at each leaf deletion the deficit drops by exactly one and at an isolated vertex deletion by three. The resulting subcubic bipartite graph has minimum degree two and at most three ports, contradicting the transfer observation. For a nonempty forest on $v$ vertices the deficit is at least $v+2$, so in particular deficit below $v+2$ proves a cycle exists.

### No high vertices

The first projection argument gave two ports in each class, equal class sizes $a=b$, and three row coset colors on $B_0$, with each cubic vertex in $A$ meeting all three. The two neighbors of any port in $A$ have different cosets: if the sum of their units belonged to the cubic background image, selecting that port's two edges and the corresponding background words would produce a nonzero zero-syndrome selection. Suppression would yield a dyadic-free graph with one port, giving a smaller counterexample by duplication. Here the projected support bound is $\lfloor(2b+1)/3\rfloor$, since at most one selected vertex starts with degree two and all rows are even. The same argument works for any one active degree-two branch in a zero-syndrome projection.

For a color $k$, let $p_k$ count the $B_0$ ports of that color and let $m_k$ count the $A$ ports missing that color. If $b_k$ counts the row vertices of color $k$, incidence counting gives $3b_k=a+p_k-m_k$. Since $\sum_k(p_k+m_k)=4$, choose $k$ with $p_k+m_k\ge1$. Take the rows of the other two colors as vertices, and suppress each $A$ vertex incident to two such rows. This is a bipartite projection (every retained pair uses both colors), and its exact deficit is $(2-p_k)+(2-m_k)=4-p_k-m_k\le3$; the only losses are original surviving row ports and the singleton incidences at $A$ ports. The no-four-cycle inequality $\binom a2\ge 3a-4$ follows by counting row pairs under the $A$ vertices, and $a\ge2$; these imply $a\ge6$. Thus the projected order $b-b_k\ge (2a-2)/3$ is at least four after rounding. It cannot be a forest and the transfer observation gives the contradiction.

### Just one high vertex

Reflect the classes if needed so that the sole high vertex $z$ is in $A$. It has degree four; all four ports are in $A$, and $B_0$ is entirely cubic. The 15:26 identities give $b=a-1$. The ordinary cubic background has $a-5$ columns, so its quotient $Q$ has dimension four. The four neighbor cosets at $z$ form a basis by full neighborhood independence. Every row coset in this basis has weight one or two (the 14:38 lemma). For each port in $A$, the sum of its two neighbor cosets also has weight one or two. A zero sum would give a zero-syndrome selection with that port active; a sum of weight at least three could be canceled by a single admissible word at $z$, again yielding a zero-syndrome selection with only one degree-two branch. These selections are forbidden by the order and suppression argument in the preceding paragraph.

Represent each row coset by an edge on five auxiliary vertices $0,1,2,3,4$: a weight-one vector represents the edge from its coordinate to $0$, and a weight-two vector the edge between its two coordinates. This is a labeling, so different rows may have the same auxiliary edge. Choose a pair $S$ of coordinates from $1,2,3,4$. Take as projected vertices those rows whose auxiliary edge crosses the cut between $S$ and its complement. Each cubic vertex of $A$ has an even number of selected neighbors because its three row cosets sum to zero, and so has either zero or two. The vertex $z$ has exactly two (the two chosen basis vectors). A port has zero, one or two selected neighbors. Suppress all labels having two, including $z$. The three nonzero row cosets in an ordinary cubic label form an auxiliary triangle: the corresponding auxiliary edges have even degrees. Its two crossing edges can meet on either side of the cut.

**Bipartiteness check and scope adjustment.** The auxiliary triangles need not all have two vertices in $S$, so the row split by its endpoint in $S$ is not necessarily a proper coloring; the edge supplied by $z$ does cross that split, but ordinary projected edges need not. For a uniformly random pair $S$, a port contributes one unit of deficit precisely when the auxiliary edge of the sum of its two cosets crosses the auxiliary cut. This has probability at most $2/3$ (it is $1/2$ if the auxiliary edge touches $0$). Hence some $S$ gives deficit at most two and at least two vertices from the two basis rows. This proves the existence of a dyadic-free simple comparison graph with a cycle and at most two degree-two vertices after peeling. **It does not prove that the comparison graph is bipartite**, so it does not yet exclude the one-high alternative. This is the additional two-defect obligation. MathLab §6 treats two-defect comparisons; the preceding argument does not assume a general two-defect repair.


## 15:50 UTC: exclude the one-high four-port case

**Partial, self-audited, not independently reviewed.** Any four-port bipartite subgraph of an unrestricted lexicographically minimum counterexample has high vertices in **both** classes. This resolves the two-defect obstacle of the previous entry using the opposite projection, not a general two-defect repair. The both-high four-port case remains.

As in the preceding one-high case, the four ports and the unique degree-four vertex $z$ lie in $A$; the other class $B_0$ is wholly cubic, and $a=b+1$. Now use $B_0$ as the branch side. Let $M$ be its full binary incidence matrix, with rows in $A$. For any $i\in N(z)$, omit column $i$ and write $C_i$ for the resulting image in the row space. The capped row at $z$ has degree three; other rows already have degree at most three. Thus the kernel/unit test gives $\dim C_i=b-1$, no row unit in $C_i$, and exactly a two-dimensional quotient. Its three nonzero cosets color the rows, and every column except $i$ meets all three colors. All three occur since at least one such column exists ($b\ge4$). In the projections below, selected rows will be vertices, while each retained label from $B_0$ yields one edge between selected neighbors, of two distinct colors. A repeated pair would give a four-cycle, and distinct projected edges have distinct labels, so dyadic cycles would lift.

### If the full matrix is not injective

Its rank is $b-1$, so $`C_i=\mathop{\mathrm{im}} M`$. The omitted column therefore also meets all three colors. Omit a color containing any port and project the other two: all retained row degrees are exactly their degrees in $F$, since every column containing a retained row supplies an edge at it. There are at most three ports, and at most one high vertex, so the high set is independent. The transfer observation of the preceding entry, using the no-high-to-port-hypothesis version, forbids this dyadic-free bipartite comparison. It is nonempty and of order at most $|G|$.

### If the full matrix is injective

Its image is a hyperplane of the row space. Let $\pi$ be its defining nonzero binary linear form, and let $e_z$ be the coordinate unit at row $z$. Then $\pi(e_z)=1$. Otherwise $M u=e_z$ for some $u$. No omitted-column image $C_i$, $i\in N(z)$, contains a unit, so all four coordinates of $u$ at $N(z)$ would have to be one. Row $z$ would then have even parity, contradictory.

Fix one $i\in N(z)$ and work in the quotient modulo $C_i$. The omitted column has nonzero coset $w$, the unique nonzero vector with $\pi(w)=0$. Its three row neighbors are $z$, a row $v$ with $\pi(e_v)=1$, and a row $u$ with $\pi(e_u)=0$: their $\pi$-values sum to zero and $z$ already has value one. The coset at $u$ is $w$, so the cosets at $v$ and $z$ are equal. Call their common color $c$, the color at $u$ color $w$, and the third color $c'$.

* If any port has color $c'$, omit that color. At label $i$ use the pair $v,u$ and discard the incidence at $z$. Every other retained row keeps its original degree, while $z$ drops to three. There are at most three ports. This is a forbidden bipartite comparison.
* Otherwise all ports have colors $c$ and $w$. Let $j$ of them have color $w$. If $j\le2$, omit color $c$, and fully omit the label $i$; its only selected row is $u$. All vertices are subcubic since $z$ is omitted. Their total deficit from three is $j+1\le3$. If $j\ge2$, omit color $w$, and fully omit label $i$ instead of joining its two selected rows of the same color. Row $z$ drops from four to three; row $v$ loses one. Thus the total deficit is $(4-j)+1\le3$, and degrees are again subcubic.

In the last two cases the retained two colors each occur, giving at least two vertices. A nonempty forest on at least two vertices would have deficit at least four. Thus a cycle exists, and peeling to minimum degree two gives the forbidden subcubic comparison with at most three ports. Any temporary degree-one row is accounted for by the deficit. This covers both ranks and all port color distributions.

Credit: the codimension-two colors and binary suppression already occur in [MathLab, Dec. 10 v1, §§6–7](https://hexagonmath.org/pdf/2612.01080v1). The single-column exchange and hyperplane color cases above are the additions; the targeted search did not verify an earlier occurrence. No priority claim.


## 16:02 UTC: subcubic comparisons need six ports; cubic counterexamples need four edge deletions

**Partial, self-audited and independently unreviewed.** Every nonempty dyadic-free simple bipartite graph of order at most $|G|$ with degrees two or three has at least six ports. If there are exactly six, three lie in each class. Consequently, **if an unrestricted lexicographically minimum counterexample $G$ is cubic**, its edge-bipartization number is at least four. This is not claimed for a graph that is minimal only among cubic counterexamples.

### Five ports

The cubic degree identity is $3(a-b)=P_A-P_B$, so with five ports the split is four and one. Orient the classes so that $A$ has four; then $a=b+1$. With $B_0$ as the branch side omit its lone port and take the repetition-code columns of all its $b-1$ cubic vertices. They give a codimension-two image and hence three nonzero row coset colors, all met by every included column. This domain is nonzero, since minimum degree two implies $b\ge2$.

The two distinct row neighbors of the omitted branch port have distinct cosets: otherwise their unit sum is in the background image. Selecting the port's two edges plus that background preimage gives an even selection with one deficient branch vertex, contradicting the strict duplication comparison, just as in the 15:38 entry. For each color $k$ let $p_k$ count the $A$ ports having that color, and let $m_k$ be one if the branch port misses color $k$, zero otherwise. Then $\sum_k(p_k+m_k)=5$. Omit a color $k$ with $p_k+m_k\ge2$, keep the remaining rows as vertices, and suppress the branch labels with two retained neighbors, including the branch port if it has two. All pairs have distinct retained colors, so this projection is bipartite. Its exact deficit is
```math
4-p_k+(1-m_k)=5-p_k-m_k\le3.
```
The first term counts surviving original row ports; the second counts singleton incidence loss at the omitted branch port when its other neighbor is excluded. Both kept colors occur, so at least two vertices remain, and any forest on that many vertices would have deficit at least four. Thus it contains a cycle. Peeling leaves a dyadic-free subcubic bipartite graph with at most three ports, contradicting the order-budget comparison. The cases through four ports were excluded earlier for subcubic graphs.

### Six ports

The degree identity permits splits $(0,6),(3,3),(6,0)$. If $A$ has no ports and $B_0$ has six, write $b=a+2$ and project from all $a$ cubic columns of $A$. The image again has codimension two. Some row color contains at least two ports. Omitting that color and projecting the other two preserves the full degrees of all retained row vertices, since every column sees all three colors. This gives a nonempty bipartite comparison of minimum degree two with at most four ports, already excluded for subcubic graphs (15:38). The reflected extreme split fails in the same way. Only the balanced six-port split survives this argument.

### Cubic edge-bipartization

Any locally maximal cut of cubic $G$ leaves at least two crossing edges at each vertex. Thus the noncrossing edges form a matching and its endpoints are exactly the ports of the spanning bipartite cut subgraph. Each crossing class contains an even number of ports, twice its number of noncrossing edges. At most three noncrossing edges would give at most six ports. Fewer than six is impossible, and exactly six would require three ports in each class, contradicting evenness. Hence every locally maximal cut, in particular every maximum cut, leaves at least four noncrossing edges. The edge-bipartization number equals the minimum number of noncrossing edges over all cuts: any deletion set permitting a two-coloring contains all original noncrossing edges of that coloring, and deleting those edges suffices.

The two-color projection again lifts with distinct labels, so all its simple cycles lift to simple cycles of twice the length. It need not be a subgraph, and the comparison uses unrestricted minimum order. Credit for suppression and three coset colors goes to MathLab §§6–7. The targeted source check did not verify the five-/six-port consequences above; no priority claim. Balanced six-port subcubic subgraphs and the both-high four-port case are not excluded here.


## 16:14 UTC: the balanced six-port case forces a nonbipartite second projection

**Partial, self-audited, independently unreviewed.** The $3+3$ six-port subcubic case has a cyclic second projection with at most three deficits, but this projection is necessarily nonbipartite. In each affine-coset projection on at least four vertices, deleting an entire direction must leave at least six total deficits. This explains why keeping two colors in the previous checkpoint does not extend immediately.

Let $F$ be a dyadic-free simple bipartite comparison graph of order at most $|G|$, with both classes of size $a$, each with three ports, and all other vertices cubic. Project from $A$ into rows $B_0$. The cubic background columns have rank $a-3$ and miss every row unit, giving quotient $Q$ of dimension three. Let $\gamma(y)$ be the nonzero coset of the row unit at $y$. These vectors span $Q$. Every cubic branch vertex has a triple of distinct neighbor cosets summing to zero. At each branch port $x$, the sum $\eta(x)$ of its two neighbor cosets is nonzero: the zero case would be a zero-syndrome selection activating the two incidences there, with one defect handled by the strict duplication order bound, as in the 15:38 entry.

For each nonzero binary linear form $\ell$ on $Q$, keep rows satisfying $\ell(\gamma(y))=1$. At each branch vertex retain a pair of selected neighbors if it has two, and suppress that label; an ordinary cubic branch never has one or three. This gives a simple dyadic-free subcubic projection $J_\ell$. The exact deficit is
```math
D_\ell = \#\{y\text{ a row port}:\ell(\gamma(y))=1\}+\#\{x\text{ a branch port}:\ell(\eta(x))=1\}.
```
The second term counts the branch ports with exactly one selected edge. The first counts retained original row ports. Every nonzero element of $Q$ evaluates to one under exactly four of the seven nonzero forms, so $\sum_{\ell\ne0}D_\ell=24$.

No selection is empty because the row cosets span $Q$. If a selection is a singleton, its one row has no cubic branch neighbors: such a branch would have exactly one selected row, violating its zero sum. At most three rows in all of $F$ have only port neighbors, by minimum degree two and the six incidences at branch ports. Distinct forms give distinct selections since the row cosets span $Q$. Thus at most three forms give singletons, each with deficit three. If every nonsingleton selection had deficit at least four, then the seven deficits would sum to at least $28-3=25$, contradictory. Some selection therefore has at least two vertices and deficit at most three, hence a cycle. If its 2-core were bipartite it would be a forbidden subcubic bipartite comparison with at most three ports. Thus its 2-core contains an odd cycle.

For any chosen $\ell$, color each projected vertex by its coset in the affine plane $\ell=1$. Each projected edge has a nonzero direction $d=\gamma(y_1)+\gamma(y_2)$ in the two-dimensional kernel of $\ell$. Distinctness of the pair's cosets holds both for ordinary columns and at branch ports by the nonzero port-sum test. Let $n_d$ count edges in direction $d$. Deleting direction $d$ makes the projection bipartite: a nonzero linear functional on $\ker\ell$ with kernel spanned by $d$ gives a two-coloring of the affine plane that separates edges of either remaining direction. If $J_\ell$ has at least four vertices and $D_\ell+2n_d\le5$, the resulting graph has a cycle (a forest would have deficit at least six), and peeling gives a subcubic bipartite comparison with at most five ports, contradicting 16:02. Therefore
```math
D_\ell+2n_d\ge6
```
for each direction in every such projection. In the cyclic low-deficit projection above, an odd cycle uses each of the three directions an odd number of times: the direction sum around a closed walk is zero and the total count is odd. Its lift is a simple cycle of length two modulo four, not a dyadic cycle.

The same argument works in the reverse orientation. A remaining route is to compare the two quotients or to use a less expensive bipartization of a low-deficit projection than deleting a complete direction. The bound does not eliminate the balanced six-port case or the full conjecture. The fixed-code suppression and coset approach come from MathLab §§6–7; the seven-form deficit count and directional threshold are the additions, with no priority claim.


## 16:26 UTC: the two six-port boundary codes are dual

**Partial, self-audited, independently unreviewed.** The two systems of seven projections are not independent. Their six-port defect traces are orthogonal complementary binary codes of dimension three. Either both directions have precisely the deficit multiset $3,3,3,3,4,4,4$, or one direction has a two-defect nonbipartite comparison. This improves the preceding average bound in the repeated-coordinate branch, but does not settle the balanced six-port case.

Let $M$ now be the full $B_0$-by-$`A`$ binary incidence matrix of the balanced six-port comparison (including ports). Write $P\subset A$ and $R\subset B_0$ for the two port triples; subscripts denote coordinate restriction. Each orientation's space of row selections with even parity at every ordinary cubic branch vertex has dimension three by the injectivity result for the cubic columns. More explicitly, put
```math
U=\{x\in\mathbf F_2^{B_0}:(M^Tx)_{A\setminus P}=0\},\qquad
V=\{y\in\mathbf F_2^A:(My)_{B_0\setminus R}=0\}.
```
On the common six coordinates $R$ followed by $P$, define the traces
```math
T(x)=(x_R,(M^Tx)_P),\qquad S(y)=((My)_R,y_P).
```
Their weights are exactly the deficits of the corresponding projections, by the 16:14 count. They are orthogonal since $x_R\cdot(My)_R=(M^Tx)_P\cdot y_P$: both equal $x^TMy$ by the ordinary-row equations. Both traces are injective and have no nonzero word of weight one. For any nonzero selection with deficit zero or one, the nonempty simple projected graph has all degrees three except at most one degree-two vertex. Its order is at most $a$ and its cycles lift by doubling. If there is a defect, duplicating and identifying at it gives order at most $2a-1<|G|$; if none it is already smaller. Both cases contradict minimum order. The two images thus have dimension three and are exact orthogonal complements in length six.

For a three-dimensional binary code, a generator column is zero exactly when the corresponding unit belongs to the dual; two generator columns are equal exactly when the corresponding coordinate pair belongs to the dual. Thus both code generators have nonzero columns. If either has repeated columns, the opposite trace has a weight-two word. If neither repeats, each generator uses six of the seven nonzero vectors in $\mathbf F_2^3$. Four nonzero evaluation forms are one on the missing vector and give weight three, while the other three give weight four. This proves the deficit dichotomy in both directions without assuming that the two sets of row cosets are themselves equal.

### The exact two-defect outcome

A nonzero selection whose trace has weight two cannot project to a forest (even a singleton has forest deficit at least three). It cannot have a degree-one vertex either, because peeling that vertex preserves a cycle and reduces its total deficit to one, producing the forbidden one-defect comparison. Hence it projects to a graph with exactly two distinct degree-two vertices and all others cubic. Both defects must lie in the same connected component, and the graph cannot have an additional component: any component with zero or one defect again contradicts minimum order, by duplication if needed. It must be nonbipartite by the bipartite port bound.

In particular a weight-two trace cannot use one row-port coordinate and one branch-port coordinate that are adjacent in $F$. If it did, the selected row port would also be the unique selected neighbor at that active branch port, and therefore receive both units of deficit, leaving degree one. The analogous restriction holds in the reverse direction with the coordinate roles exchanged.

The dual-code statement uses MathLab's local parity projection, but adds the joint boundary pairing and the weight-two localization. The targeted source check did not locate this pairing in that work. No priority claim. The nonbipartite two-defect graphs and the six-distinct-columns case remain to be handled; neither is a resolution of the Erdős–Gyárfás conjecture.


## 16:38 UTC: a two-defect output cannot be bipartized by one vertex or one edge

**Partial, self-audited, independently unreviewed.** In the weight-two branch of the balanced six-port argument, the projected two-defect graph remains nonbipartite after deletion of any one vertex or one edge. If exactly two edge deletions make it bipartite, they are disjoint cubic–cubic edges, one inside each resulting color class, and the original ports are in opposite classes. The projected graph is not ruled out.

Let $J$ be the connected simple dyadic-free projected graph from a weight-two trace, of order $m\le a$ and with exactly two ports (degree two), all other vertices cubic. Its degree sum $3m-2$ implies even $m$. Minimum degree two rules out $m\le2$; at $m=4$ this degree sequence would give $K_4$ minus an edge, with a four-cycle. Thus $m\ge6$.

Use the earlier transfer statement: a cyclic subcubic bipartite comparison of order at most $|G|$ and total deficit at most five is impossible. Indeed, peel its vertices of degree at most one without losing the cycle; the remaining minimum-degree-two graph has at most five ports. A forest with $v\ge1$ vertices has total deficit at least $v+2$, including any isolated vertices.

* Deleting one edge leaves $m$ vertices and total deficit four, hence preserves some cycle. If it made the graph bipartite, the transfer statement would apply.
* Deleting a vertex of degree $`d\in\{2,3\}`$ leaves $m-1$ vertices and total deficit $2+2d-3$, at most five. Again there is a cycle because any forest on $m-1$ vertices has deficit at least $m+1\ge7$. So this deletion cannot yield a bipartite graph either.
* Deleting two distinct edges leaves $m$ vertices and total deficit six, and a cycle since $m+2>6$. If this graph is bipartite, no vertex can have degree at most one: peeling even one would give a cyclic bipartite comparison with deficit at most five. Thus the deleted edges had four distinct cubic endpoints (a repeated cubic endpoint, or any endpoint already a port, would now have degree at most one). The resulting graph has degrees two and three, exactly six ports, and minimum degree two. Each connected component is a bipartite comparison to which the six-port lower bound applies. There can be only one component, and its port split is exactly three per side.

In the resulting bipartition each deleted edge had its endpoints in the same class, since otherwise restoring that edge would make a single-edge deletion sufficient. If the two edges belonged to the same class, that class would have at least four ports. Thus one edge is in each class; the two deleted-edge endpoints per class leave one slot for an original port, so the two original ports have opposite colors.

This applies to the nonbipartite two-defect output itself, without making it a subgraph of the original minimum counterexample. MathLab's binary suppression and two-defect framework supply the setup; the vertex/edge bipartization restrictions here follow from the six-port bound in this note. The targeted search did not locate these exact restrictions; no priority claim. In the rigid two-edge equality case the bipartite remainder is again a balanced six-port graph, so this is a constraint, not a descent that automatically terminates.


## 16:50 UTC: the distinct-trace branch is the cut/cycle pair of a tetrahedron

**Partial, self-audited and independently unreviewed.** In the six-distinct-generator-column branch, the two boundary traces are canonically of cut/cycle type on a labeled copy of $K_4$. This gives three exact port-split profiles, determines when the full incidence matrix is singular in this branch, and supplies a strict descent test for projected graphs. It does not exclude any of the three profiles outright.

Use the six boundary coordinates $R$ (row ports) and $P$ (branch ports) of the 16:26 entry. After a change of basis taking the missing vector to $111$, the six columns of the first trace-code generator are $e_i$ and $e_i+e_j$ for $1\le i<j\le3$. They are exactly the reduced incidence columns for the six edges on vertices $0,1,2,3$: $e_i$ labels $0i$ and $e_i+e_j$ labels $ij$. Thus the first trace runs over the cuts of this auxiliary $K_4$; its orthogonal complement, the reverse trace, runs over even edge sets, i.e. its cycle space. These labels describe the boundary code, not edges in $F$. No identification of graph vertices or new cycle lift is implicit.

The weight-three words are the four vertex stars in the forward code and the four triangles in the reverse code. The following counts refer to selected **row** ports in those four projections. In reverse, the row ports lie on the triple $P$, not $R$.

| Shape of $P$ in the auxiliary $K_4$ | Complement $R$ | Forward row-port counts | Reverse row-port counts |
| --- | --- | --- | --- |
| Triangle | Star | $3,1,1,1$ | $3,1,1,1$ |
| Star | Triangle | $0,2,2,2$ | $0,2,2,2$ |
| Three-edge path | Three-edge path | $1,1,2,2$ | $1,1,2,2$ |

Indeed the first list consists of the vertex degrees of $R$, and the second consists of $3-\deg_P(v)$ as the triangle omits vertex $v$. A 3-edge subgraph of $K_4$ is one of the displayed three types. The other three nonzero words have weight four, represented by the $2+2$ cuts and by the four-cycles respectively.

The rank of the full incidence matrix $M$ is $a-3$ plus the rank of the three additional branch-port columns modulo the cubic background. Their cosets are precisely the generator columns on coordinates $P$ of the forward trace (the functionals $x\mapsto(M^Tx)_P$ on the three-dimensional background annihilator). In the auxiliary representation, they have rank two if $P$ is a triangle and rank three if $P$ is a tree. Thus within this branch the full incidence matrix is singular with nullity one exactly for the first profile, and is invertible for the other two. For tree $P$, requiring a unit syndrome on one branch port corresponds to the fundamental cut obtained by removing that edge of the tree: in the star profile all three such projections have deficit three; in the path profile the end edges have deficit three and the middle edge has deficit four.

### A strict descent if a projection can be bipartized cheaply

If a balanced six-port witness exists, take one of smallest order among such dyadic-free bipartite subcubic comparisons of order at most $|G|$. Let a projection have $v$ vertices, deficit $D$, and let $\tau$ be the least number of edges to delete to make it bipartite. If $v\ge5$, then
```math
D+2\tau\ge7.
```
Otherwise the resulting graph is bipartite with total deficit at most six and cannot be a forest ($v+2\ge7$). Peel vertices of degree at most one. A cycle remains, so the earlier port theorem forces exactly six ports, three per side. Starting with at most six deficits, no peeling could have been needed (it would drop the deficit below six). Either way the resulting balanced six-port witness would have order at most $v\le a<2a$, contradicting the size choice. Consequently any weight-two or weight-three projection on at least five vertices must need at least three or two edge deletions, respectively, to become bipartite; any weight-four projection on at least five vertices must need at least two. The inequality has no asserted extension to tiny projections that may become forests.

The standard reduced-incidence representation is used only as linear algebra. MathLab's projection framework and the preceding duality provide the connection to Erdős–Gyárfás. No priority claim. The remaining test is to use each labeled profile to find a cheap bipartization or to force a dyadic cycle directly without one.


## 17:02 UTC: the six-port descent has base objects; the cubic core has no small edge cut

**Partial, self-audited, independently unreviewed.** The minimum-order descent at 16:50 does not in itself attack existence: the unconstrained balanced six-port family already contains $C_6$. Even insisting on cubic vertices leaves a dyadic-free theta graph. The structural replacement below restricts all balanced six-port comparisons, not just a size-minimum member.

### Explicit base objects and scope of the descent

The six-cycle is bipartite, dyadic-free, and all six vertices are ports. Its equal sides have size three. The forward trace has row generator columns the three coordinate units, and the branch generator columns the three pair sums (each branch port is incident to two distinct rows). Hence the branch triple is a triangle in the auxiliary $K_4$ and the row triple is a star. This is an actual example in that profile, not a minimum-degree-three counterexample. Since six is the smallest possible order for a six-port graph, the global minimum used in the 16:50 descent test is attained already here. In particular its projections are too small for the stated five-vertex threshold, so the test provides no general exclusion.

For a connected example with cubic vertices, take two cubic vertices joined by three internally disjoint paths of length three. This theta has exactly the three six-cycles obtained by taking two paths, no dyadic cycles, and three ports in each class. Label the selected row side by its three ports and its cubic vertex. The unique ordinary branch column is the sum of the three port units. The three row-port cosets in the quotient are distinct nonzero with sum zero; the row coset of its cubic vertex is independent of that plane. The three branch-port cosets are the sums of that extra coset with the three row-port cosets. The six trace columns are distinct, and their row triple is a triangle, hence their branch triple is a star. Thus the second profile also has an actual example. The path profile is not decided here. Any future descent must preserve an additional property derived from the original minimum-degree-three setting; just retaining balanced six ports, or even retaining a cubic vertex, is insufficient.

### Balanced six-port comparisons are subdivisions of a 3-edge-connected cubic core

Let $F$ be any simple bipartite dyadic-free comparison of order at most $|G|$ with degrees two or three and exactly six ports. By 16:02 its split is $3+3$. Every component would need six ports by that same theorem, so $F$ is connected. It has no bridge: either shore of a bridge would have at most one vertex of degree below two after deletion, and hence would contain a cycle (a tree on at least two vertices has two leaves; a singleton shore would contradict minimum degree two). In both shores together, the original six deficits increase by only two. After peeling, each cyclic bipartite shore would require at least six ports, impossible.

Now take an edge cut of size $k=2$ or $3$. Each shore is connected, since each component of a shore would have at least two cut edges in the bridgeless graph, and $k\le3$. If both shores contain cycles, each of their 2-cores needs six deficits. Their total before peeling is $6+2k$, so:
- At $k=2$, both cannot be cyclic. An acyclic shore is a tree and contains no cubic vertices: summing original degrees over that shore gives $2(|S|-1)+2=2|S|$. Thus the shore is a path of ports, with a singleton allowed.
- At $k=3$, if both are cyclic, there can be no peeling because the total deficit is exactly twelve. Each shore has six ports, with three in each color class, and exactly three of its ports were already ports of $F$ (the cut adds three deficits). Cut edges on each shore have distinct cubic endpoints; an original port or a repeated cubic endpoint would otherwise have fallen below degree two. If one shore is acyclic, the same tree sum with three cut edges shows it has exactly one original cubic vertex.

If any cubic vertices exist, suppress each maximal chain of ports to a single edge between cubic endpoints, allowing parallel edges. The resulting cubic multigraph has no edge cut of size one or two: any such cut would lift to a cut of that size in $F$, by cutting each crossing chain once, with both shores containing cubic vertices. This contradicts the bridge and two-edge conclusions. There is also no loop, since a loop at a cubic core vertex would leave one edge connecting it to the rest, a bridge (one lone cubic vertex is impossible by parity). The edges of the core carry nonnegative integer subdivision counts summing to six, and its lifted cycle lengths are the corresponding edge counts plus subdivision weights. This gives a geometric starting point for the remaining nontrivial comparisons without presuming a dyadic-free minimum-degree-three graph.

The source comparison is MathLab's subcubic deficit framework and the preceding port bound; the cut argument and explicit trace examples are included here to delimit the route, not to claim priority for the graphs themselves. No full solution or new closed case is claimed.


## 17:14 UTC: consequences for actual cubic cut interfaces

**Partial, self-audited, independently unreviewed.** The subcubic port theorem constrains actual edge interfaces in an unrestricted minimum counterexample, without assuming a new property of the abstract six-port family. It gives a forbidden range for cuts with both shores bipartite and a lower bound on the edge-bipartization number of a subcubic cut block.

### Both shores bipartite in cubic $G$

Suppose the unrestricted lexicographically minimum counterexample $G$ is cubic, and both induced shores of a proper nonempty vertex cut are bipartite. Fix a two-coloring of each shore (if there are multiple components, any two-coloring suffices). Let $k$ count edges between the shores. Flipping the coloring of one whole shore interchanges the monochromatic and bichromatic interface edges and does not change the shore edges. Thus some orientation has at most $\lfloor k/2\rfloor$ monochromatic edges, an edge deletion set that makes $G$ bipartite. By 16:02 at least four deletions are necessary, so $k\ge8$. No minimum internal degree hypothesis on the shores is needed.

For $k=8$ or $9$ the two orientations have monochromatic counts $4$ and $k-4$ after selecting the smaller. Write $m_{00},m_{11}$ for the monochromatic counts by color, and $m_{01},m_{10}$ for the cross-interface counts in the two opposite color coordinates (first index in the first shore). In cubic $G$, any coloring satisfies $3(n_0-n_1)=2(m_{00}-m_{11})$, by subtracting degree sums. With $m_{00}+m_{11}=4$, divisibility by three forces $m_{00}=m_{11}=2$. Apply the same identity after flipping the second shore: the monochromatic counts then are $m_{01},m_{10}$. They sum to four if $k=8$, forcing two each; if $k=9$ they sum to five, forcing one and four in some order. Thus the $2$-by-$`2`$ interface count matrix at eight edges is all twos, and at nine edges it has diagonal twos and off-diagonal entries one and four (with respect to the orientation chosen). These are necessary edge-count conditions, not exclusions of eight or nine. If both shores were bipartite and separated by six edges, the first conclusion already gives a contradiction; a balanced six-port bipartite shore in cubic $G$ must have a nonbipartite opposite shore.

### Edge bipartization of a subcubic cut block

Let $H$ be a cut block from Ducoffe–Dumitru's structure theorem in an unrestricted lexicographic minimum counterexample, with its root $r$ of degree two and every nonroot cubic in $H$. The whole $G$ need not be cubic. Then making $H$ bipartite needs at least three edge deletions.

Choose a maximum cut of $H$ and let $t$ be its monochromatic edge count. Moving a single vertex cannot improve it, hence every nonroot has at least two crossing edges and the root has at least one. If the root has two crossing edges, the crossing graph has $1+2t$ ports and minimum degree two, so the six-port lower bound implies $t\ge3$. If the root has one crossing edge, exactly one of the $t$ monochromatic edges touches it. Delete the root and then the $t-1$ remaining monochromatic edges. The resulting subcubic bipartite graph has total deficit $2+2(t-1)=2t$: before the edge deletions only the two root neighbors have deficit one. It has a cycle if $t\le3$: the block order $h$ is odd by degree sum, and $h\ge7$ since at order five the degrees $2,3,3,3,3$ would give thirteen pairs of neighbors counted with multiplicity on only ten possible unordered vertex pairs, forcing a four-cycle; orders one and three cannot support a cubic vertex. Thus there are at least six vertices after removing the root and a forest would have deficit at least eight. At $t\le2$, peeling would give a bipartite comparison with at most four ports, impossible.

The equality case $t=3$ has the following constraints. If the root has two crossing edges, the seven ports split $5+2$ with five on the root side: each monochromatic edge contributes two ports to its own class, the root adds one to its class, and the difference of port counts is divisible by three. If the root has one crossing edge, the graph after root and monochromatic-edge deletion must have exactly six ports split $3+3$. It could not have had a vertex below degree two because peeling would reduce the deficit below six. The two deleted edges not touching the root therefore have distinct endpoints and avoid both root neighbors. The two root neighbors start as one port in each class (one crossing and one monochromatic root edge); the other two deleted edges must lie one inside each class to give the $3+3$ split.

Credit: the cut-block structure is Ducoffe–Dumitru's, and suppression starts from MathLab. These interface restrictions are consequences of the preceding subcubic port theorem. The targeted source check did not verify the exact cut widths or equality profiles above. No priority claim. The full conjecture, mixed-degree cut blocks, and the equality cases just listed remain open in this argument.


## 17:38 UTC: tight row trimming with one high vertex on one side

**Partial, self-audited, independently unreviewed.** In the four-port both-high boundary, if one class contains a unique high vertex, every high vertex on the other side has degree four. Moreover their four-neighbor column groups have an acyclic binary exchange pattern after taking a common quotient. This does not yet exclude this boundary.

Let $A$ contain just one high vertex $z$, of degree $p$, and $B_0$ contain $t\ge1$ high vertices. By 15:26 the high row neighborhoods are mutually disjoint and contain only cubic nonports. No row in $B_0$ of high degree is adjacent to $z$. In the projection from $A$, retain exactly three arbitrary ordinary neighbors at each high row, omit the other neighbors at those rows, and omit the ports of $A$. Every remaining ordinary column still has exactly three incident edges, since rows were retained. By the tight equality of the 15:26 dimension bound the quotient by all retained ordinary columns has dimension exactly $p$. The $p$ neighbor-unit cosets of $z$ span that quotient by full neighborhood independence.

Let $C_0$ be the image of the common ordinary columns that avoid **all** high rows. Form $W$ by quotienting the row space by $C_0$ and by the span of the $p$ neighbor units at $z$. The latter span modulo $C_0$ has dimension $p$, since it is independent even modulo any larger retained ordinary image. For each high row $j$, take the vectors in $W$ given by the ordinary columns of all its neighbors. Choosing any three from every group gives a basis of $W$: the retained ordinary columns are independent before adding the units at $z$, and the neighborhood independence lemma says that adding these $p$ units gives a full basis modulo $C_0$. Thus $\dim W=3t$.

Fix a group and any triple in every other group. Quotient by those $3(t-1)$ vectors. Every triple of vectors from the remaining group must be a basis of the residual three-dimensional binary space. There can be at most four such vectors: choose the first three as a basis; any other vector must be their sum, since all three of its coordinates must be one to replace any one basis vector. A fifth would repeat the fourth and destroy independence. The row was high, so its degree is exactly four. This holds for every high row in $B_0$. In particular if the two sides each have exactly one high vertex, both degrees are four and the port split is $2+2$ by the degree equality.

### Acyclic exchange constraint

Choose three of the four vectors in each group as the reference basis of $W$. Write $W$ as the direct sum of the spans of these reference triples. In each group $j$, the fourth vector has component $(1,1,1)$ in its own reference triple, by the same single-replacement test. Draw a directed edge from group $j$ to a different group $k$ if its fourth vector has any nonzero coordinate in the reference triple of $k$.

If this digraph had a directed cycle, take a shortest one. Among its vertices there are no other directed edges: an extra edge would shorten it along the original cycle. For each group of this cycle replace the reference vector at a coordinate where the incoming fourth vector is one, using the group's own fourth vector as replacement. Keep all other reference vectors. Modulo the unreplaced reference vectors, the replacement matrix on the cycle coordinates is the identity plus the permutation matrix of the cycle. Its all-ones vector is in the kernel over $\mathbf F_2$. This contradicts the fact that every simultaneous choice of three vectors per group is a basis. Thus the digraph is acyclic. Some group has no outgoing edge, so in that group the sum of its four vectors is zero already in $W$ itself. Equivalently the sum of the four original cubic columns is in the span of the common background plus the neighbor units of $z$.

This final relation is in a quotient; its lifting does not automatically give a dyadic-free graph of minimum degree three, because keeping all four incidences at one high row would reuse that row label. That is the next obstruction. The fixed-code projection and independent neighborhood comparison are credited as above to MathLab and this notebook respectively; the arbitrary-triple equality and exchange constraint are the additions here, with no priority claim or conjecture resolution.


## 17:50 UTC: what the zero-sum group actually forces

**Partial, self-audited, independently unreviewed.** The zero-sum group from 17:38 can be lifted into an ordinary four-terminal comparison when its compensating subset has size zero or at least three. It cannot be treated as a dyadic-free projection after splitting the high row. Instead, all three pairings force a simultaneous disjoint-path condition. This does not exclude the four-port boundary.

Keep the notation of 17:38, and choose a high row $y$ in a group with no outgoing exchanges. Its four cubic branch neighbors, denoted $u_1,u_2,u_3,u_4$, have column sum in the fixed background plus the span of the neighbor units of $z$. Write that relation as the sum of the four columns, a subset of the common background columns, and the units corresponding to a subset $T\subset N(z)$ being zero. This representation is unique: the ordinary background map is injective and the $p$ neighbor units are independent modulo its image. Select the indicated ordinary branches with all their incidences; at $z$ select just the edges going to $T$, omitting $z$ if $T$ is empty. All row parities are even. Row $y$ has four incidences, every other high row has zero, and each ordinary row has zero or two.

Suppress the ordinary two-incidence rows and omit $y$ entirely, forming $J$. Every projected edge has a distinct row label. Its endpoints are distinct and repeated pairs would produce a four-cycle in $F$. It is dyadic-free because its cycles lift with twice the length. The four $u_i$ have degree two and are pairwise nonadjacent in $J$: an edge between any pair would use a second common neighbor besides $y$ in $F$. The other ordinary vertices are cubic. If $T$ is nonempty then $z$ has degree exactly $|T|$ in $J$.

### Admissible compensation: $T$ empty or $|T|\ge3$

There are exactly four degree-two vertices in $J$. If $J$ were bipartite, the preceding four-port theorem would prohibit it: its order is at most $a$, and it either is subcubic or has at most a single high vertex. The transfer doesn't need the high set to come from an original embedding when it is independent, as it is here. Thus $J$ contains an odd cycle.

For any perfect matching $M$ of the four ports, add its two edges to $J$. This gives a simple graph of minimum degree three and order less than $|G|$, so it has a dyadic cycle. Such a cycle must use **both** added edges. With neither edge it lifts through the distinct ordinary row labels to a dyadic cycle in $F$. With exactly one edge it also lifts to a simple dyadic cycle, using $y$ exactly once for that new edge. Both are impossible. Deleting the two new edges from the forced cycle therefore gives two vertex-disjoint paths in $J$ whose endpoint matching is different from $M$ and whose lengths sum to $2^k-2$ for some $k\ge2$. These statements hold for every one of the three $M$; in particular, at least two distinct endpoint matchings admit such linkages. There is no claim that the exponents agree for different matchings.

These two path lengths cannot be equal: if both are $2^{k-1}-1$, each path on its own would close through $y$ in the original $F$ to make a simple dyadic cycle of length $2^k$. More generally no simple path between distinct ports in $J$ has length $2^j-1$ for $j\ge1$, by that same closure. In contrast, adding a single new graph vertex joined to all four ports gives another strict comparison of minimum degree three (order at most $a+1<a+b\le|G|$, since $b\ge4$). A dyadic cycle must use the new vertex, yielding a simple path between some two ports of length $2^j-2$ for $j\ge2$. This comparison does not double the two new edges in the lift, so it supplies that path length, not a contradiction.

### The outstanding algebraic and graph-theoretic gaps

If $|T|$ is one or two, $z$ itself has degree one or two, so the pairing repairs do not yet give minimum degree three. The basis-exchange proof supplied no lower bound on the weight of $T$. Even in the admissible case, the forced pairings yield unequal path lengths and a single repeated-$`y`$ closed walk under the double lift. Neither the walk nor the total path length alone guarantees a dyadic simple cycle. These are the exact limits of this lift. The suppression comparison starts from MathLab §§6–7; the exchange relation and its application to the four port pairings are this campaign's continuation, with no priority claim.
