# Extending a partial projection onto the truncated Witt graph

Research note for <https://github.com/1337isnot1337/solved-conjectures/issues/1357>, 27 December 2026. OpenAI Codex and Cinna Davis.

The sharp bound in <https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/WITT.md> assumes a locally surjective homomorphism. We derive such a map under weaker conditions, allowing some vertices to have no prescribed images.

Write $`W`$ for the truncated Witt graph. For a graph $`F`$, let $`R_F`$ consist of ordered pairs joined by a walk of length **exactly two**, allowing the endpoints to coincide.

**Theorem 1.** Suppose $`G`$ is a finite simple graph without isolated vertices, with line graph of diameter at most three. Let $`A`$ be a vertex cover of $`G`$ and $`f:A\to V(W)`$ a map satisfying both conditions below.

* Every edge of $`W`$ is the image of some edge of $`G[A]`$.
* For $`x,y\in A`$, if $`(x,y)\in R_G`$ then $`(f(x),f(y))\in R_W`$. The middle vertex need not belong to $`A`$.

Then $`f`$ extends uniquely to a locally surjective homomorphism $`G\to W`$. In particular if $`\Delta(G)\le D`$, the earlier theorem gives
```math
|E(G)|\le (253/225)D^3
```
with its full equality restrictions. This includes the case of any homomorphism onto the edges of $`W`$, with local surjectivity automatic. It also covers adjoining an independent set of new vertices to a copy of $`W`$ provided no two old vertices gain a two-step connection that they lacked before.

This is a statement about the edge count. It does not exclude equality for unbounded $`D`$, which would refute the exact threshold inequality in Problem 1.12 of <https://arxiv.org/pdf/2607.02698v1#page=4>. The unrestricted problem is open in this work.

## A bound inside the third distance layer

We use the model, spectrum and intersection array recorded at <https://aeb.win.tue.nl/drg/graphs/M24.html> and distance transitivity as recorded at <https://www.math.mun.ca/distanceregular/graphs/truncated-witt.html>. The vertices are the 506 octads of the Witt system $`S(5,8,24)`$ avoiding a fixed point. Distinct vertices at distances one, two and three have intersection sizes zero, four and two respectively. To see this using only the design, the 15 neighbors of any vertex are eight-sets on the remaining 15 points. Each pair meets in at most four points by the Steiner property. If $`r_t`$ are their replication numbers, then
```math
120^2/15\le\sum r_t^2\le120+4\cdot15\cdot14=960 .
```
Equality gives intersection four for all pairs. Thus the 210 vertices at distance two from a fixed vertex meet it in four points. The 506 octads form a 2-design by subtracting the counts through the excluded point in the Witt system. The replication and pair numbers are 176 and 56. The intersection sizes $`s`$ with the fixed vertex over the remaining 280 vertices have $`\sum s=8\cdot175-4\cdot210=560`$ and $`\sum s(s-1)=56\cdot55-12\cdot210=560`$. Hence $`\sum(s-2)^2=0`$.

The layers about any root have sizes $`1,15,210,280`$. The numbers of neighbors one level closer, in the same level and one farther are respectively
```math
(0,0,15),\qquad (1,0,14),\qquad (1,2,12),\qquad (9,6,0).
```
We write $`N`$ for open neighborhoods in $`W`$ and $`H_i`$ for the graph induced by the layer at distance three from $`i`$.

**Lemma 2.** The graph $`H_i`$ has independence number at most 112. In the equality case every vertex outside the independent set has exactly four neighbors in it.

The 15 neighbors of any $`y`$ form a symmetric $`(15,8,4)`$ design on the complementary 15 points. Indeed their incidence matrix $`B`$ has row sums eight and $`BB^\top=4(I+J)`$ where $`J`$ is the all-ones matrix. Invertibility gives the same column sums and the same column Gram matrix.

For each point $`t`$ let $`p_t`$ indicate the octads containing it. On $`W`$ the adjacency operator sends $`p_t`$ to $`8(\mathbf 1-p_t)`$, by the preceding design. These columns have rank 23 since their Gram matrix is $`120I+56J`$. Their sum is $`8\mathbf 1`$. Thus they span the constants and the entire $`-8`$ eigenspace, whose multiplicity is 22. All other eigenvalues are at least $`-3`$.

Restrict the columns to $`H_i`$. For $`y\in H_i`$ the six neighbors of $`y`$ in $`H_i`$ meet $`i`$ in two points each, and the other nine meet it in four. If $`t\notin y`$, the sum of $`|z\cap i|`$ over the eight $`z\in N(y)`$ containing $`t`$ is 24 for $`t\notin i`$, and 28 for $`t\in i`$. Indeed $`i\setminus y`$ has six points and the design gives respectively $`6\cdot4`$ and $`8+5\cdot4`$. Thus the number of those eight in $`H_i`$ is respectively four and two. The restricted columns consequently satisfy
```math
A(H_i)p_t=c_t(\mathbf1-p_t),\qquad
 c_t=4\ \text{if }t\notin i,\qquad c_t=2\ \text{if }t\in i.
```
Their span contains the constants and has least eigenvalue at least $`-4`$. On its orthogonal complement the Rayleigh quotient is at least $`-3`$ by extending by zero to $`W`$. For an independent set of size $`s`$, apply the lower bound $`-4`$ to its centered indicator. Since $`H_i`$ is 6-regular, this gives $`6s^2/280\le4(s-s^2/280)`$, or $`s\le112`$. Equality makes the centered indicator a $`-4`$ eigenvector and gives the stated four neighbors.

## Which sets of neighbors can occur?

**Lemma 3.** Let $`C`$ be a nonempty set of vertices of $`W`$ pairwise at distance two. Suppose that for each $`i\in C`$, the set $`V(H_i)\setminus N(C)`$ is independent, where $`N(C)=\bigcup_{j\in C}N(j)`$. Then $`C=N(v)`$ for a unique vertex $`v`$.

Put $`n=|C|`$. At least $`280-112=168`$ vertices in $`H_i`$ must be covered. Each other member of $`C`$ covers twelve, so $`n\ge15`$.

We first show $`n\le20`$. If 21 members were present, form their $`21\times23`$ point incidence matrix $`B`$. Its row Gram matrix is $`4(I+J)`$. For a column of sum $`r`$ the diagonal entry of the projection $`P`$ onto the row space is $`r(22-r)/88`$. The residual $`u=(I-P)\mathbf1`$ has that coordinate $`1-r/11`$ and squared norm $`23-16\cdot21/22=85/11`$. The projection onto the row space enlarged by $`u`$ therefore gives
```math
\frac{r(22-r)}{88}+\frac{(1-r/11)^2}{85/11}\le1.
```
For $`6\le r\le16`$ the first term already exceeds one, and for $`r=5,17`$ the sum exceeds one. Hence $`r\le4`$ or $`r\ge18`$ and $`r^2\ge22r-72`$. Summing gives the contradiction $`4\cdot21\cdot22\ge22\cdot168-72\cdot23`$.

For each $`y`$ put $`a_y=|N(y)\cap C|`$. Call the sets $`N(y)\cap C`$ of size at least two lines. Each pair of $`C`$ is on exactly one line, since the graph has no four-cycle. A line containing all of $`C`$ gives the conclusion immediately as $`15\le n`$ and the degree is 15. From now on suppose no line does.

For $`a_y\ge3`$ all members of $`C\setminus N(y)`$ are at distance three from $`y`$. In fact $`y\notin C`$ and if some $`j\in C`$ were at distance two from $`y`$, only two neighbors of $`y`$ could be at distance two from $`j`$. In particular every line has size at most nine, using a member outside the line and the last row of the array. If $`a_y=2`$, at most two members outside the line are at distance two from $`y`$. To see this, each of the 210 vertices at distance two from $`y`$ picks out exactly two of its 15 neighbors at distance two from that vertex. Each unordered pair occurs equally often by distance transitivity, since the two neighbors determine their unique common neighbor $`y`$. Hence each occurs twice.

Let $`L`$ be the largest line size, $`b_2`$ the number of lines of size two and $`B_0=\sum_{a_y\ge2}(a_y-1)`$. Counting repeated coverage in $`H_i`$ gives
```math
\sum_{y\in V(H_i)} (a_y-1)_+
 =12(n-1)-|N(C)\cap V(H_i)|\le12(n-15).
```
On summing and using $`\sum_y a_y(a_y-1)=n(n-1)`$, the preceding distance counts give
```math
nB_0-n(n-1)-2b_2\le12n(n-15),\qquad
 B_0-\frac{2b_2}{n}\le13n-181. \tag{1}
```

The pair count gives $`B_0-2b_2/n\ge n(n-1)/5`$ if $`L\le5`$, since $`1-2/n\ge2/5`$. This exceeds the right hand side of (1) for $`15\le n\le19`$. If $`L\le4`$ the denominator five improves to four, also excluding $`n=20`$. On the other hand
```math
B_0\ge L-1+L(n-L).
```
Indeed each other line meeting a fixed largest line contributes one unit per pair it joins from that line to its exterior. For $`6\le L\le9`$ the right hand side is at least $`6n-31`$ by concavity in $`L`$ and the two endpoints. Then $`(1-2/n)(6n-31)>13n-181`$ throughout $`15\le n\le20`$, contradicting (1).

Only $`L=5,n=20`$ remains. Here $`B_0\ge79`$ and $`10(B_0-79)\le b_2`$ by (1). The pair count gives $`380\le5B_0-3b_2`$. Together these force the integer $`B_0`$ to equal 79. Every line must therefore meet a chosen largest line. Every exterior point is on exactly five lines, one to each of its points. To account for 19 partners, four lines have size five and one has size four. Thus $`b_2=0`$.

Now (1) is an equality, so every $`V(H_i)\setminus N(C)`$ is independent of size exactly 112. Take a line with center $`y`$ and a member $`i`$ outside the line. We have $`y\in H_i`$. Every neighbor of $`y`$ is outside $`N(C)`$. Indeed a member of the line cannot be adjacent to a neighbor of $`y`$ by triangle-freeness, and every member of $`C`$ off the line is at distance three from $`y`$. Thus $`y`$ has all six neighbors in $`H_i`$ outside $`N(C)`$, contrary to Lemma 2. This proves Lemma 3, including uniqueness by the absence of four-cycles.

## Proof of Theorem 1

For any two edges of $`G`$, some endpoint of one is joined to an endpoint of the other by a two-step walk. The line diameter gives distance at most two, and a distance-one connection can be extended by traversing one of the two edges. At distance zero use a backtrack.

First consider an edge inside $`A`$ with images $`i,v`$. For every edge of $`H_i`$, choose a representing edge inside $`A`$. Its endpoints have images at distance three from $`i`$, so the two-step connection uses the endpoint with image $`v`$. Thus the vertices in $`H_i`$ outside $`R_W(v)=\{w:(v,w)\in R_W\}`$ form an independent set. We need $`|R_W(v)\cap V(H_i)|\ge168`$. This is impossible if $`v=i`$ or $`v`$ is at distance two or three from $`i`$. Indeed, for adjacency matrix $`T`$ and distance matrices $`T_2,T_3`$, the array gives
```math
T_2=T^2-15I,\qquad
 T_2^2=210I+28T+111T_2+72T_3 .
```
So for distance two or three, at least 72 of the 210 vertices at distance two from $`v`$ are at distance two from $`i`$, leaving at most $`211-72=139`$ possible. Consequently $`f`$ carries every edge inside $`A`$ to an edge.

Take $`z\notin A`$ and set $`C=f(N_G(z))`$, a nonempty set since the complement of $`A`$ is independent and there are no isolated vertices. Its distinct members are at distance two by the hypothesis on $`R_G`$. For $`i\in C`$ take an edge from $`z`$ to a vertex with image $`i`$. For every edge of $`H_i`$, its representing edge inside $`A`$ must have an endpoint joined by a two-step walk to $`z`$. The middle vertex belongs to $`A`$ and its image lies in $`C`$, so that endpoint has image in $`N(C)`$. Lemma 3 applies. Give $`z`$ the unique label $`v`$ with $`N(v)=C`$. This is forced for any homomorphic extension since $`|C|=15`$. The extended map is a homomorphism.

Finally, apply the same argument to each vertex of $`A`$ using the extended homomorphism. All two-step connections project to two-step walks, including those with new middle vertices, so Lemma 3 again gives a full neighborhood. This proves the theorem.
