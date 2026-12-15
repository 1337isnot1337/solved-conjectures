# Transversals after local deletions from odd abelian group tables

[Issue 357](https://github.com/1337isnot1337/solved-conjectures/issues/357) · [ProofAtlas rank 485](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares) · [Sources and checks](resilience-audit.md)

**Partial result toward Ryser's conjecture.** Let $G$ be a finite abelian group of sufficiently large odd order $n$. In its addition table, forbid up to $`10^{-8}n`$ cells in **each** row, column and symbol class. There is still a transversal. In particular, an odd Latin square that agrees this closely with the table has a transversal using only unchanged cells. The rest of the square can be arbitrary.

Here is a stronger completion result. Use three separate copies of $G$, called parts, for rows, columns and **negated** symbols. The table consists of the triples $`(x,y,z)`$ with $`x+y+z=0`$. A matching is a set of triples with no shared vertex. A balanced set has equal size in the three parts. Sums count the labels with their multiplicities across parts.

**Theorem.** Set $`\delta=10^{-8}`$. Remove at most $`\delta n`$ vertices per part, leaving a balanced set $V$. Forbid any set of table triples of maximum vertex degree at most $`\delta n`$. Then $V$ has a perfect matching by allowed triples if and only if its sum is zero.

In particular, take a Latin square obtained by changing entries of the table, with at most $`\delta n`$ old triples lost at any vertex. For **any** partial transversal of size at most $`\delta n`$ made of changed cells, there is a full transversal using **exactly** these changed cells if and only if

```math
\sum_{(x,y)\ \mathrm{prescribed}}\big(x+y-L(x,y)\big)=0.
```

Indeed $`\sum G=0`$ by inverse pairing. Remove the prescribed vertices, and forbid the lost triples. This also shows that if the number of changes per vertex is at most $`\delta n/2`$, one can find at least $`\lfloor\delta n/2\rfloor`$ pairwise disjoint full transversals of unchanged cells, by repeatedly forbidding used triples. Relabelling each of the three parts independently is harmless.

## Proof strategy

Necessity follows by summing triples. For sufficiency, we adapt the opposite-pair absorption method of [Müyesser and Pokrovskiy, Sections 5.1–5.4](https://arxiv.org/pdf/2204.09666v3#page=24). The key issue here is that forbidden triples can be chosen adversarially, including inside any small configuration we would like to use.

1. Set aside a small random supply of opposite pairs. A construction on a subdivided complete bipartite graph will cover any small balanced zero-sum remainder by spending equally many pairs in each part.
2. Prepare additional vertices that can cover whatever pairs remain, provided the number spent in each part is a fixed small number. The construction also allows the number spent to be rounded up to this number.
3. The whole reserve has sum zero and is balanced. Outside it, obtain a matching leaving very few holes by correcting the fractional degrees and applying the hypergraph matching theorem. The first two steps finish the matching.

In this proof a pair means two vertices with labels $`u,-u`$ in one part, with $`u\ne0`$. The parts are always distinguished. A label in one part can recur in another. Odd order ensures that the eligible vertices split into disjoint pairs before any vertices are removed.

## Combining two triples of holes

Fix an input of two distinct vertices in each part, with total label sum $s$. We will use seven pairs per part, disjoint from the input. We cover the six input vertices and all but one vertex of each part of those pairs by 15 allowed triples. The three output vertices sum to $s$. When $`s=0`$ we can require that they form an allowed triple themselves.

The construction first chooses output labels $`u_0,u_1,u_2`$ uniformly subject to $`u_0+u_1+u_2=s`$. These specify one pair in each part. Index parts and the two sides of $`K_{3,3}`$ by $`0,1,2`$, using indices modulo three. Subdivide each edge $`ij`$ once. The two resulting links, from the left and right respectively, have parts $`i+j`$ and $`i+j+1`$. At the new vertex add a dangling end of part $`i+j+2`$. Thus each vertex of the subdivided graph has one incidence of each part. In each part place the two inputs and $`-u_k`$ for that part $k$ on its three dangling ends, in any fixed order. Write $`d_{ij}`$ for the label at the subdivision of $`ij`$. Their sum is zero.

Each link is to receive opposite labels at its endpoints, in its own part. Put $`a_{ij}`$ at the left original vertex and $`b_{ij}`$ at the right original vertex on their respective links. The conditions that the three incidences at every vertex sum to zero are precisely

```math
\sum_j a_{ij}=0,\qquad \sum_i b_{ij}=0,\qquad b_{ij}=d_{ij}-a_{ij}.
```

Thus the matrix $a$ has zero row sums and specified column sums $`\sum_i d_{ij}`$. Its upper left two-by-two block is arbitrary, and the other entries are then forced. Use the uniform choice from these $`n^4`$ possibilities. The graph has 15 vertices and 18 links, six links of each part. Its vertices give the promised triples once we avoid coincidences, unavailable vertices and forbidden triples.

**Two-coordinate uniformity.** Conditional on the outputs, any two distinct entries of $a$ are independent and uniform on $G$. Indeed after removing the two corresponding edges, $`K_{3,3}`$ stays connected. Prescribe the two entries, set the remaining entries off a spanning tree arbitrarily and solve along the tree by stripping leaves. The last equation is automatic by equality of the two totals. This gives exactly $`n^2`$ choices, without any field assumption.

Consequently two link labels in the same part are independent and uniform, since links belonging to one original edge are in different parts. Every original vertex gives a uniform table triple and every subdivision vertex gives a uniform triple through its fixed dangling label. In particular the chance of a forbidden triple at any one vertex is at most $`\delta`$. When $`s=0`$ the output triple before choosing the links is uniform too.

Take all $`n^6`$ choices, counting assignments with multiplicity. At least half use distinct available pairs in each part, avoid the inputs and use only allowed triples, including the output triple when required. Indeed the 21 pair representatives are individually uniform. Each has probability at most $`2\delta+5/n`$ of hitting zero, a removed vertex or an input in either sign. A coincidence up to sign within a part costs at most $`2/n`$ per comparison by the preceding uniformity, including comparison to the output by conditioning. Add at most $`16\delta`$ for forbidden triples. The union bound is less than one half for large $n$.

## A common supply of pairs

Put $`\rho=10^{-9}`$ and $`M=\lfloor\rho n\rfloor`$. In each part independently choose a uniform set of $M$ available pairs, those with both vertices in $V$. Denote their union by $Q$, identifying the pairs with their vertices where convenient.

There is a constant $`\eta>0`$ for which we can fix $Q$ having the following two properties. In either property we may exclude any further $`\eta n`$ pairs of $Q$.

* Every six-vertex input in $V$ as above admits the combining construction using pairs of $Q$ outside the exclusions.
* We can take one unexcluded pair per part and cover the six vertices by two allowed triples with opposite labels.

For the first assertion, the expected number of successful assignments inside $Q$ for one input is at least $`c n^6`$ for a constant $`c>0`$. Indeed each successful assignment uses seven distinct pairs per part, and the probability all are chosen is at least $`(\rho/2)^{21}`$ for large $n$. Any fixed pair occurs in at most $`42n^5`$ assignments by individual uniformity. Exchanging one pair in a sample therefore changes the count by at most $`84n^5`$. Expose the three samples one draw at a time without replacement. The conditional expectations for any two choices of the next draw differ by at most this bound, by transposing these choices in the continuations. Azuma's inequality gives failure probability $`\exp(-\Omega(n))`$ for falling below half the expectation. This works simultaneously for all at most $`n^6`$ ordered inputs. Excluding $`\eta n`$ pairs costs at most $`42\eta n^6`$ assignments.

For the second assertion start with the $`n^2`$ zero-sum triples. At least half have no zero entry and both signs available and allowed, by the same union bound. Each requires three specific pairs and any one pair belongs to at most $`2n`$ choices. The same concentration argument gives a positive constant times $`n^2`$ choices before exclusions. Take $`\eta`$ sufficiently small for both conclusions and less than $`\rho/10`$.

Fix $`k=\lfloor\eta n/10\rfloor`$. Any balanced zero-sum remainder outside $Q$, of size $t$ per part with $`2\le t\le k/7`$, can be covered while spending exactly $k$ pairs per part. Group the remainder arbitrarily into triples meeting all parts. Combine two, then combine their output with the next, and continue. Exclude previously spent pairs on each call, including the pair of each current output. The output itself is an input vertex on the next call. Its opposite was covered at the preceding call. The last output is an allowed triple as its sum is zero. We spent $`7(t-1)`$ pairs per part. Use the second property greedily to reach $k$. The same padding works if $`t=0`$. At every step at most $`3k\le\eta n`$ pairs have been excluded.

## Covering the unspent pairs

We need a fixed set of extra vertices, chosen before the remainder is known. We give the details because the forbidden cells matter in both settings of every switch.

**Two choices.** Given two disjoint pairs in the first part with representatives $p,q$, take the following two vertices in each other part, where $b$ is free.

```math
b,\ b+p+q\qquad\text{and}\qquad -p-b,\ -q-b.
```

Matching them in the displayed order uses $`p,-p`$. Crossing the order uses $`q,-q`$. The vertices in each part are distinct since $`p\ne\pm q`$. For uniform $b$, each of the four potential triples is uniform through its fixed first vertex.

**A bounded list of choices.** Given $`1\le d\le100`$ disjoint pairs in the first part, with representatives $`p_1,\ldots,p_d`$, we can set aside at most 600 fresh vertices that, together with **any one** of these pairs, have a perfect matching. Choose a fresh second-part pair $`\pm b`$ and fresh third-part pairs $`\pm c_i`$ with $`c_i=-p_i-b`$. Require that each triple $`(p_i,b,c_i)`$ and its negative are allowed. With uniform $b$, each violation has probability at most $`\delta`$. Within the third part the only possible collisions between pairs have $`2b=-p_i-p_j`$, with at most one solution for each comparison, since $n$ is odd. Avoid zero representatives too.

For each consecutive pair of third-part pairs install a separate two-choice switch, permuting parts. For input $j$, use its two triples with the pair of $b$ and the pair of $`c_j`$. Switch $i$ uses the pair of $`c_i`$ for $`i\lt j`$ and that of $`c_{i+1}`$ for $`i\ge j`$. This covers the auxiliary set exactly. The number of fresh vertices is $`2+2d+4(d-1)\le600`$.

These choices work while at most $`10^{-4}n`$ vertices in total are unavailable, including removals and earlier reservations. In the first draw of $b$, at most $202$ uniform labels must avoid these vertices and at most $200$ potential triples must be allowed. Thus the failure probability is at most $`202\cdot10^{-4}+200\delta+O(1/n)\lt1`$. Each two-choice switch has its own draw with just four labels and four potential triples. All labels of the input list are reserved beforehand.

**The template.** Use [Montgomery's robustly matchable bipartite graph, as stated in Müyesser–Pokrovskiy, Lemma 5.17](https://arxiv.org/pdf/2204.09666v3#page=33). For all large $h$ it has maximum degree 100, a left set of size $`3h`$ and right sets $`Y,Y'`$ each of size $`2h`$. The left set can be matched perfectly to $Y$ together with **any** $h$ members of $`Y'`$.

Use a separate copy for each part with $`h=M-k`$. As $`h\le M\le 2h`$, restrict $`Y'`$ to just $M$ positions before assigning any vertices. Delete the other $`2h-M`$ positions and their incident edges. Every $h$-subset of the retained positions is still an eligible choice in the original graph. In particular no left vertex is isolated. Identify the retained positions with the $M$ pool pairs in that part. For $Y$ take $`2h`$ fresh pairs. Reserve exactly these $`M+2h`$ pairs per part before building the switches. At each left vertex apply the bounded-list construction to the pairs in its neighborhood, using fresh auxiliary sets across all vertices and parts. There is always enough room. The total number of vertices removed or used at any stage is bounded by

```math
3\delta n+24h+3\cdot 3h\cdot600\lt 10^{-4}n.
```

There are also enough fresh opposite pairs, as each previously unavailable vertex rules out at most one pair in its own part.

Let $R$ consist of all the right-set vertices and all auxiliary vertices. If $k$ pool pairs in each part are spent, exactly $h$ pool pairs there remain. Use these as the chosen members of $`Y'`$. A perfect matching of each template now assigns one pair to each left vertex. The corresponding bounded-list choices cover $R$ except for exactly the spent pairs. This holds for **every** such choice. In particular, $R$ is balanced and has sum zero, since the covered vertices and the spent pairs have both properties.

## Finding an almost perfect matching outside the reserve

Put $`W=V\setminus R`$, a balanced zero-sum set. Consider the allowed triples inside $W$. At every remaining vertex at most $`\lambda n`$ of its original $n$ triples are missing, with $`\lambda=10^{-3}`$. Indeed each missing vertex in either other part costs at most one triple, and the forbidden triples cost at most $`\delta n`$ more.

We include a fractional correction to obtain vanishing relative degree errors, even though $`\lambda`$ is fixed. Give every surviving triple weight $`1/n`$. Write $`r_v`$ for one minus the weighted degree on $W$, extending $r$ by zero outside $W$. The residual totals in the three parts coincide since $W$ is balanced and each edge meets each part once. Let $`\mu`$ be this common total divided by $n$. On each surviving triple add

```math
\frac{r_x+r_y+r_z-2\mu}{n}
```

to the weight. Over the full table this increment would sum to $`r_v`$ through vertex $v$, as the labels in each other part run over the entire group. Each omitted term has size at most $`5\lVert r\rVert_\infty/n`$. Hence the new residual norm is at most $`5\lambda\lVert r\rVert_\infty`$. Repeating, we obtain weighted degree exactly one everywhere on $W$. Each weight $`w_e`$ stays between $`1/(2n)`$ and $`2/n`$, since the total absolute correction is at most $`5\lambda/((1-5\lambda)n)`$.

Retain triples independently with probabilities $`nw_e/2`$. By Chernoff bounds and a union bound there is a sample with all degrees $`n/2+O(\sqrt{n\log n})`$. Codegrees are at most one. By [Pippenger and Spencer's chromatic index theorem](https://doi.org/10.1016/0097-3165(89)90074-5), its edges partition into at most $`(1+o(1))n/2`$ matchings. The average size of these matchings is at least $`(1-o(1))|W|/3`$ by summing degrees in one part. Choose a largest one.

Its uncovered vertices still sum to zero and number $`t=o(n)`$ per part. If $`t=1`$, remove any one edge from the matching, so $`t=2`$. For all sufficiently large $n$ we have $`t\le k/7`$. The common supply covers these vertices using $k$ pairs per part, and the templates cover the remaining reserve. All triples used are allowed. This proves the theorem.

## An application with whole rows replaced

There is a different regime in which the deletion hypothesis on rows can fail completely. Suppose a Latin square of sufficiently large odd order $n$ agrees with an abelian group table outside $t$ rows, where $`2t^2\le n`$. The $t$ rows may each disagree everywhere. The square still has a transversal.

Write $T$ for these rows. At every column $c$ the new entries there have the form $`c+\pi_c(r)`$, where $`\pi_c`$ permutes $T$, since the other rows are unchanged. For $`r,s\in T`$ let $`m_{rs}`$ count columns with $`\pi_c(r)=s`$. A uniform column $C$ gives

```math
\mathbb E\sum_{r\in T}\frac1{m_{r,\pi_C(r)}}=
\frac{|\{(r,s):m_{rs}>0\}|}{n}\le\frac12.
```

Fix the permutation given by a column attaining at most this bound. Process its assignments in increasing order of their multiplicities $`m_1\le\cdots\le m_t`$. We have $`i/m_i\le1/2`$. For assignment $i$, choose a realizing column avoiding all previous columns and symbols. At most $`2(i-1)`$ choices are excluded, since for this assignment the symbol is the column plus a fixed group element. The resulting partial transversal has total defect zero because the assigned labels permute $T$. Remove its vertices and apply the theorem with no forbidden triples. Indeed $`t\le\delta n`$ for sufficiently large $n$, and all remaining rows are unchanged. The same reasoning works after permuting the three parts.
