# Reversing the matching at the triangle and sewing a ten-port plane

Consider the [three coordinate patterns](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md) for a simple graph whose ordinary vertices are quintic. All nine root edges are prescribed outwards and have distinct owners. Every cut with at least two vertices on both sides has width at least eight. The ordinary vertices split into $`A,B`$ with exactly three intraclass edges forming an unmarked triangle $`T\subset A`$. Four marks $`M\subset A\setminus T`$ and five vertices $`P\subset B`$ own the root edges. Write $`U=A\setminus(T\cup M)`$, $`A'=A\setminus T`$ and $`\rho`$ for the matching rank on $`B`$ after matching $`U`$. Assume the three triangle planes have joint rank six and the marked spaces have one of the three patterns in the linked proof.

**In patterns I and III, any two vertices of $`B`$ can be discarded while matching the others perfectly to $`A'`$.** Consequently the opposite matching problem has rank three. If the neighbors of any one $`B`$ vertex attain that rank then all nine root directions extend. A second criterion constructs a full orientation when a rank-two shore carries the five $`B`$ root ports, even when boundary owners repeat.

## Reserving two columns and reversing the matching

To discard distinct $`b,c\in B`$, match $`U`$ and one additional slot for each mark, while reserving $`b,c`$ as two singleton slots. In the quotient defining $`\rho`$ the two columns have rank two. The additional Hall tests are equivalent to

```math
 \dim((W+\mathop{\mathrm{span}}N(I))/W)\ge |I|
 \qquad(I\subseteq M),\qquad W=\mathop{\mathrm{span}}(b,c).
```

Indeed, testing marked slots with both singleton slots gives this inequality. Removing a singleton reduces the rank by at most one. The rank formula already accounts for all subsets of the original rows. In patterns I and III, the minimum joint ranks for one, two, three and four marks are at least $`3,4,5,6`$ respectively, by counting distinct lines in each coordinate, truncated at two. Hence all tests hold. In pattern II the only exception to these lower bounds is the pair of marks sharing their entire three-space. The test for this pair holds exactly when $`W`$ is not contained in their common space. In particular, every named triangle plane meets that three-space in a line and passes.

Suppose a perfect matching exists after discarding two vertices of $`P`$. Every member of $`B_0=B\setminus P`$ can then be matched into $`A'`$. The residual rank on the new columns $`A'`$ is three since $`|A'|-|B_0|=3`$. On $`L\subseteq A'`$ it is

```math
 \sigma(L)=\min_{S\subseteq B_0}(|N_{A'}(S)\cup L|-|S|).
```

If $`\sigma(N_{A'}(b))=3`$ at some $`b\in B`$, match $`B_0`$ and three extra incoming slots at $`b`$ to distinct senders in $`A'`$. For $`b\in B_0`$ its baseline slot and the three extra slots use the same neighborhood. The displayed formula checks Hall whether or not a test includes that baseline slot. The sizes force every $`A'`$ to be used. Direct these matched edges from $`A'`$ to $`B`$ and every other ordinary cross edge from $`B`$ to $`A`$. Each $`A'`$ sends once. Each $`B`$ vertex receives once, or four times at the exceptional vertex, counting the root edges. All triangle spokes enter $`T`$, whose cyclic orientation gives outdegree one there. This proves the nine-port extension.

## Five incoming and five outgoing ports on a bipartite shore

Let a bipartite shore have parts $`C,D`$ with $`|D|=|C|+2`$. Its internal graph is simple, all degrees including ports are five, and all ten ports belong to $`D`$. Assume each subset of at least two vertices has at least eight boundary incidences, counting edges to other vertices and ports to the exterior. Five prescribed incoming ports have five distinct owners $`P_0\subset D`$. Write $`t_b`$ for the number of outgoing ports at $`b`$ and $`D_0=D\setminus P_0`$.

**The ten-port prescription extends if every nonempty $`S\subseteq D_0`$ has $`|N(S)|-|S|\ge2`$. In particular it extends whenever at most one outgoing incidence has its owner outside $`P_0`$.** For the second assertion put $`f=|N(S)|-|S|`$. The cut around $`S\cup N(S)`$ has width $`5f+2\sum_{b\in S}t_b`$, by subtracting twice the number of internal edges. If the outside total is at most one, every row of $`D_0`$ has at least four distinct neighbors, so this cut has width at least eight. This forces $`f\ge2`$.

Use the matching on $`D_0,C`$. Its column quotient has rank three, and any two distinct columns are independent by the surplus hypothesis. As above a vertex $`b`$ with neighbor rank three supplies the exception with four incoming edges. All others receive once, counting the prescribed incoming port at each of $`P_0`$. Direct the matched internal edges $`C\to D`$ and the other internal edges $`D\to C`$. We prove the existence of such a vertex.

Suppose all neighbor ranks are at most two. Omit $`H=\{b\in P_0:t_b\ge2\}`$, of size at most two. Each remaining incoming owner has at least three distinct neighbors, as does every row of $`D_0`$ by the singleton surplus test. Each such neighborhood therefore spans a plane. Every $`C`$ vertex has five distinct neighbors and belongs to at least one of these planes. For each of the $`n`$ resulting planes $`W`$ take all physical columns $`C_W`$ of $`C`$ in it, all $`l_W`$ baseline rows supported on these columns, and the $`k_W`$ retained incoming owners whose neighbors span this plane. The [flat identity](THREE-OCCUPIED-LINES-IN-THE-FOUR-MARK-PATTERN.md#the-vertices-in-one-flat) gives $`|C_W|=l_W+2`$. The row sets of distinct planes are disjoint since the planes share at most one physical column. If $`t_W`$ is the number of outgoing ports at their rows, degree counting gives the width

```math
                          10-3k_W+2t_W .
```

Assign each $`C`$ vertex to a containing plane maximizing its incident edges to that plane's rows. A losing plane has at most two such incidences, so its cut decreases by at least one on losing that column. If at least two row vertices remain then its final cut has width at least eight. This covers all planes having a retained incoming owner, since at least three distinct columns imply $`l_W\ge1`$. The only other possibility is a plane with exactly one baseline row and no incoming owner. It has exactly three columns by the flat identity, hence the lone row has three internal neighbors and two outgoing ports. Its initial width is fourteen and its loss count is at most three. In every case the number of columns lost by a plane is at most its initial width minus eight.

Total losses are $`\sum_W |C_W|-|C|=2n-3`$ since $`\sum_W l_W=|D_0|=|C|-3`$. The sum of the upper bounds just obtained is

```math
 \sum_W(10-3k_W+2t_W-8)
 =2n-5+\sum_{b\in H}(3-2t_b)\le2n-5 .
```

This contradiction proves the theorem. If exactly two outgoing incidences have owners outside $`P_0`$ and the prescription fails, some surplus is at most one. The cut formula forces that surplus to equal one and that shore to contain both incidences, giving a width-nine cut. Each tested set has ordinary neighbors because every baseline row has at most two ports in this case. When the two owner lists are individually distinct and meet in three, sign reversal similarly gives a second width-nine shore containing both incoming owners outside the outgoing list. These shores differ because the first excludes all incoming owners.

## Sewing to the original triangle

Let $`W`$ be a plane spanned by physical $`B`$ columns and satisfying the four-mark quotient tests above. Form $`Q=U_W\cup B_W`$ from all its physical columns and all $`U`$ rows having every neighbor in it. The flat identity gives $`|B_W|-|U_W|=2`$. All ten ports of $`Q`$ are owned by $`B_W`$, and the required cut lower bound holds since $`z,T`$ remain outside. Suppose $`P\subseteq B_W`$. Give all five root ports their prescribed incoming direction and all five other ports the outgoing direction.

If this ten-port prescription extends, it extends on the original graph. Reserve two distinct columns in $`B_W`$. They span $`W`$, so the quotient tests give a perfect matching of $`A'`$ to the remaining $`B`$ vertices. Its $`U_W`$ rows use every unreserved column in $`B_W`$ by their cardinalities. Thus the exterior has a perfect matching between $`A'\setminus U_W`$ and $`B\setminus B_W`$. Direct it from $`A`$ to $`B`$ and every other exterior ordinary cross edge from $`B`$ to $`A`$. This directs all nonroot boundary edges out of $`Q`$. Direct all nine root edges out of $`z`$ and orient the triangle cyclically. Each exterior $`A'`$ vertex sends once, each exterior $`B`$ vertex receives once and every triangle vertex sends once. Repeated owners on either side of the interface preserve these counts. In particular the ten-port theorem gives an extension when at most one of the five nonroot boundary incidences has its owner outside $`P`$.

In pattern III this argument applies to any such physical plane, including a named triangle plane. For the latter, the three distinct spokes of its named triangle vertex are among the five outgoing incidences. In a failure the remaining two outgoing incidences share their $`B_W`$ owner. To prove this restriction use the [classification of the unmarked rows](SWITCHING-UNMARKED-VERTICES-IN-THE-FOUR-MARK-PATTERN.md#the-planes-containing-the-remaining-physical-rows). If an exit goes to another marked space, the column lies on a coordinate line and the [single-column cut test](THREE-OCCUPIED-LINES-IN-THE-FOUR-MARK-PATTERN.md#the-vertices-in-one-flat) requires an exit to each of the two incident marked spaces at that same column. The other named triangle planes have zero intersection with this one. If the exit goes to a row in an added plane, deleting its column from that added plane leaves at least three rows and changes its width from ten to $`5+2a`$, where $`a`$ counts incidences from the column into the added plane. Width at least eight requires two exits at that column. These exhaust the possibilities. Consequently a placement with this common owner in $`P`$ and at least two of the three spoke owners in $`P`$ permits the full root orientation. The coordinate pattern alone leaves both that placement and attainment of rank three in the reversed matching problem undetermined.
