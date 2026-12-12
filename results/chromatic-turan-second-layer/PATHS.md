# Paths of missing pairs and the next range of the chromatic Turán problem

Let $`r\ge2`$ and $`k\ge1`$ be fixed. We forbid $`K_{r+1}`$ and require chromatic number at least $`r+k`$. Use the [structure theorem](STRUCTURE.md) and write $`N=n-k`$. The size and spectral assertions below concern all sufficiently large $`n`$.

**Theorem.**

1. The lower bound $`\Lambda_r(r+k)\ge k`$ in [Tyomkyn and Uzzell, Lemma 4.11](https://arxiv.org/pdf/1409.8665v1#page=16) is attained if and only if $`k\le r-1`$. The same condition characterizes equality in $`W_*\ge k(2r-3)`$ for the spectral cost. Every forest on $`r`$ vertices with $`k`$ edges occurs as the missing pairs of a witness attaining both bounds.
2. If $`4k\le3r`$ and $`k\ge2`$, the unique adjacency spectral maximizer also maximizes the number of edges. The maximum number is

```math
 t_r(n+k)-kn+k-\binom{k}{2}
 -\max\{0,4k-2r,16k-10r\}.
```

For $`3k\le2r`$ the [edge theorem](PROOF.md) and [spectral theorem](SPECTRAL.md) already give this since the third entry of the maximum is at most the second. Here we give the remaining construction, including the common boundary.

**Construction for $`4k\le3r,\ 2r\le3k`$.** Put $`u=3r-4k`$ and $`v=3k-2r`$. Take the join of $`u`$ copies of the [three-part block](PROOF.md#1-three-building-blocks), denoted by $`D`$, and $`v`$ copies of the [four-part block](#4-the-four-part-block), denoted by $`Q`$. Give each of the $`r`$ independent parts $`p=\lfloor N/r\rfloor`$ vertices. Increase $`N-rp`$ distinct sizes by one, as follows.

1. Enlarge the end parts of the $`Q`$ blocks, giving each block one enlargement before giving any block two.
2. Enlarge part one of every $`D`$, then part three of every $`D`$.
3. Enlarge the middle parts of the $`Q`$ blocks, completing a pair before starting another.
4. Enlarge the middle parts of the $`D`$ blocks.

The exceptional vertices are additional. Indeed $`3u+4v=r`$ and $`2u+3v=k`$. Choices within a step give isomorphic graphs.

## 1. Realizing every forest

For an admissible graph with a distinguished $`r`$-clique, take $`U_i`$ to be the independent part of vertices seeing exactly the representatives other than $`i`$. Let $`F`$ contain all remaining vertices. The two costs in the structure theorem satisfy

```math
 L\ge |F|\ge k,\qquad W\ge (2r-3)|F|.
```

Indeed the parts plus distinct colors on $`F`$ suffice, and each exception sees at most $`r-2`$ representatives. In either equality case $`F`$ is a $`k`$-clique and each exception misses exactly two representatives. The argument in [Section 2 of the edge proof](PROOF.md#2-why-exactly-two-missing-parts-per-exception) then shows that the missing pairs are a forest, even for $`k=1`$. That argument uses only the stated equality conditions and the chromatic requirement. In particular $`k\le r-1`$. The edge minimum $`L_*`$ is precisely $`\Lambda_r(r+k)`$, since optimizing the distinguished clique in a given graph maximizes its degree sum.

Conversely take any such forest on the parts. Identify the exceptions with its edges and make them a clique. We first describe an adjacency rule. A vertex rooted at $`i`$ belongs to $`U_i`$ and carries a set $`S`$ of forest edges, precisely the exceptions it **misses**. The representative at $`i`$ misses just the edges incident with $`i`$. Each part is independent. Vertices rooted in different components are adjacent. Within a tree two vertices at different roots $`i,j`$ are adjacent exactly when at least one of them misses an edge of the path from $`i`$ to $`j`$.

This rule forbids $`K_{r+1}`$. If a clique uses the exceptions in a set $`A`$, at most one further vertex can have its root in each component of the spanning forest with just the edges $`A`$. There are $`r-|A|`$ components. Conversely the prescribed nonedges between parts are necessary. Two adjacent vertices both seeing a whole path, its exceptions and the representatives off the path would form a forbidden clique. Thus for a saturated graph with this forest the rule is exact. The rule allows every other edge between parts simultaneously.

For the witness take a vertex $`(i,H)`$ for each root $`i`$ and every connected subtree $`H`$ containing it. Let it miss exactly the edges with one endpoint in $`H`$. The singletons give the representatives. Each vertex sees all representatives other than its own because a path to a different root ends with an edge missed by that representative. Consider any proper coloring. For each exceptional edge $`e`$, all regular vertices of its color have roots in one side of its tree cut at $`e`$. Indeed, each misses $`e`$ and two on opposite sides would be adjacent by the rule. Orient $`e`$ from this side to the other, choosing either direction if no regular vertex uses its color.

Now let $`H_i`$ consist of the vertices reachable by directed paths from $`i`$, including itself. All boundary edges point into $`H_i`$. Hence $`(i,H_i)`$ cannot have any exceptional color. These $`r`$ vertices are pairwise adjacent. For distinct roots in the same tree at least one cannot reach the other, so one of the two subtrees has a boundary edge on their path. Thus at least $`r+k`$ colors are required. Both costs attain their lower bounds.

## 2. A cost per tree

We now consider a spectral maximizer or the selected edge maximizer of the structure theorem, with $`k\le r-1`$. The preceding realization forces the equality conditions there. The graph is saturated. In addition to the adjacency rule, the missed set of a regular vertex rooted at $`i`$ is exactly the boundary of the component $`H`$ of $`i`$ after deletion of its missed edges. Indeed, restoring all missed exceptions outside that boundary preserves the rule for its adjacencies. A path using any restored edge must already have crossed the retained boundary. The clique test in Section 1 still applies.

Consider one tree with $`d\ge1`$ edges. Write $`d_i`$ for its degrees and $`A=\sum_i\binom{d_i}{2}`$. Write $`M`$ for its missing cross-edges and $`J`$ for the sum, over regular vertices at roots $`i`$ in this tree, of $`d_i-|S|`$. These are exactly the tree contributions to $`M,J`$ in the [edge proof](PROOF.md#3-necessary-missing-edges-and-lost-adjacencies). For $`0\lt t\le1`$ put $`h=1-t`$. We claim

```math
 \boxed{d-t^2 A+M-tJ
 \ \ge\ 2(d-1)^2+h\big((1+t)A+4d-2\big).}
```

An isolated root contributes zero to the left side. The term $`2(d-1)^2`$ on the right is used only for $`d\ge1`$.

At every root $`i`$ select one vertex missing nothing and one missing just $`e`$ for each edge $`e`$ incident with $`i`$. These exist by the common-neighbor and middle-part recolorings in [Sections 2–3 of the edge proof](PROOF.md#2-why-exactly-two-missing-parts-per-exception). At a leaf the second vertex can be its representative. For $`d_i\ge 2`$, the recoloring at the middle of a two-edge path gives one vertex missing exactly its second edge, for each choice of that edge. Call these vertices the selected vertices. Between two roots exactly $`d_i d_j`$ selected pairs are nonedges, since all but one selected vertex at either end see the entire path. Hence their contributions are

```math
 M_0=\sum_{i\lt j} d_i d_j=2d^2-d-A,
 \qquad J_0=\sum_i d_i^2=2d+2A.
```

Take any other vertex with root $`i`$ and subtree $`H`$. Let $`q`$ count the edges of $`H`$ incident with $`i`$, $`l`$ its other edges and $`s`$ the boundary edges away from $`i`$. Its contribution to $`J`$ is $`q-s`$. It has exactly

```math
 \sum_{j\in H\setminus\{i\}}d_j=q+2l+s
```

missing pairs to selected vertices in other parts. At a root $`j`$ of the subtree other than $`i`$, all but the one selected vertex missing the first edge toward $`i`$ see the whole path back. A root outside the subtree contributes no missing pair here. The identity counts edge ends. The increase in $`M-tJ`$ against the selected vertices is therefore

```math
 (2-h)(s+l)+h(q+l).
```

Missing pairs between two unselected vertices can only increase the cost.

For a fixed root $`j`$, all but at most one neighbor $`i`$ must have some vertex in $`U_i`$ that sees $`ij`$ but misses another edge at $`j`$. Otherwise for two such neighbors $`i,i'`$ the two sets seeing their respective edges would have no edge between them. Coloring $`ij,ji'`$ by $`i,i'`$ and moving both sets to one fresh color saves a color. The other exceptions use distinct fresh colors. Each witness is unselected, since it misses a nonincident edge.

For each of at least $`d_j-1`$ ordered choices $`(i,j)`$ take one such witness. Charge a unit of $`q`$ for $`ij`$ and $`d_j-1`$ units of $`s+l`$ for the other edges at $`j`$. All are available since $`j\in H`$. For a single witness serving several choices the charged edges are distinct because different neighbors of $`i`$ are nonadjacent. Summing over unselected vertices gives

```math
 \sum q\ge d-1,\qquad
 \sum(s+l)\ge\sum_j(d_j-1)^2=2A-d+1.
```

Substituting in $`d-t^2 A+M_0-tJ_0+(2-h)\sum(s+l)+h\sum(q+l)`$ proves the bound.

## 3. Equality for short paths

Suppose $`t\lt1`$ and we have equality in Section 2 for a path with $`d=2`$ or $`3`$. All the counted lower bounds must be tight. In particular each internal root $`j`$ selects one neighbor $`i`$ with a witness. Its subtree uses $`ij`$, and no uncharged edges occur in any $`q`$. Also $`l=0`$ everywhere. When $`d\le3`$ the internal roots have disjoint sets of neighbors, so the witnesses have distinct roots. Each witness therefore has subtree the single edge $`ij`$, and every other unselected vertex has singleton subtree. Two witnesses at different roots must be adjacent, as otherwise the bound omits a missing pair.

For $`d=2`$ either endpoint can be the witness root. This is exactly $`D`$ with the witness at part three after reflection if necessary. For $`d=3`$ denote the roots along the path by $`1,2,3,4`$ and its edges by $`a,b,c`$ in order. Each of the two witnesses has one of the following locations.

| Internal root | Choice of witness root | Missed set of that witness |
| --- | --- | --- |
| 2 | 1 | $`\{b\}`$ |
| 2 | 3 | $`\{a,c\}`$ |
| 3 | 2 | $`\{a,c\}`$ |
| 3 | 4 | $`\{b\}`$ |

The choice of roots 3 and 2 gives a missing pair between witnesses. The choice of 3 and 4 admits a six-coloring. Give the three exceptions their own colors $`a,b,c`$. Color every regular vertex missing nothing by a fourth color. Among the remaining vertices use the following rules.

- At root 1 use $`a`$, and at root 2 use a fifth color.
- At root 3 use $`c`$ when missed and $`b`$ otherwise.
- At root 4 use $`b`$ on the witness and a sixth color on the ordinary vertices.

The only shared exceptional color between parts is $`b`$ at roots 3 and 4. Its users there both see $`c`$ and so are nonadjacent. A coloring saving a color on this block saves a color on the join, since any component uses at most its number of parts plus its number of exceptions. Reflection excludes roots 1 and 2 as well. Thus the two witnesses must be at roots 1 and 4.

## 4. The four-part block

Define $`Q`$ by the adjacency rule of Section 1 on the path $`1,2,3,4`$ of Section 3. Write $`i_f`$ for the vertex at root $`i`$ missing nothing, and use the letters of a nonempty missed set as the subscript otherwise. Include exactly these types, with the ordinary type repeated to fill the given part size.

| Part | Ordinary type | Other types, one of each |
| --- | --- | --- |
| 1 | $`1_a`$ | $`1_f,1_b`$ |
| 2 | $`2_{ab}`$ | $`2_f,2_a,2_b`$ |
| 3 | $`3_{bc}`$ | $`3_f,3_b,3_c`$ |
| 4 | $`4_c`$ | $`4_f,4_b`$ |

Its clique number is four by the rule and the ordinary representatives. Its chromatic number is seven. To see this, suppose it has a six-coloring. The ordinary representatives have distinct colors labeled by their parts. A regular vertex at root $`i`$ can only use color $`i`$ or one of the two spare colors. The three exceptions form a triangle. Each can take a part color only at an incident root. At least one exception takes a part color, and if only one does, the vertex $`i_f`$ at its chosen root has no color.

For each exception taking a part color, its neighbors in that part must use the two spare colors. The table gives an obstruction in these forced sets for every remaining choice up to reflection. A dash means a spare color. With two part colors used, the displayed path has odd length and both ends see the exception using a spare color, so its ends would have to take the same color. With three part colors used, the three listed vertices form a triangle. The entries follow directly from the missed sets and the adjacency rule.

| Colors of $`a,b,c`$ | Path or triangle |
| --- | --- |
| $`(-,2,3)`$ | $`2_f,3_b`$ |
| $`(-,2,4)`$ | $`2_f,4_b`$ |
| $`(-,3,4)`$ | $`3_c,4_f`$ |
| $`(1,-,3)`$ | $`1_f,3_b,1_b,3_f`$ |
| $`(1,-,4)`$ | $`1_f,4_b,1_b,4_f`$ |
| $`(2,-,3)`$ | $`2_f,3_b,2_b,3_f`$ |
| $`(1,2,3)`$ | $`1_f,2_a,3_b`$ |
| $`(1,2,4)`$ | $`1_f,2_a,4_b`$ |

This proves the claim since seven colors plainly suffice. The parameters $`(A,M,J)`$ are $`(2,17,10)`$ for $`Q`$ and $`(1,7,6)`$ for $`D`$. For $`Q`$, the selected vertices give $`M_0=13,J_0=10`$. The two end witnesses add two missing pairs each and zero net change to $`J`$. Both blocks attain the bound in Section 2 for all $`0\lt t\le1`$.

## 5. Optimizing the forest

Assume $`4k\le3r`$ and $`2r\le3k`$. The forest has $`b=r-k`$ components. Now write $`A,M,J`$ for sums over the entire forest. The elementary inequality $`2(d-1)^2\ge6d-10`$ for positive integers is sharp precisely at 2 and 3. For a component with no edges the affine lower bound, including the term $`-2h`$, holds strictly. Summing gives

```math
 k-t^2A+M-tJ
 \ \ge\ 6k-10b+h\big((1+t)A+4k-2b\big).
```

We have $`A\ge k-b`$, since $`\binom{j}{2}\ge j-1`$ for integer degrees $`j`$. Equality requires all degrees one or two. The proposed join attains both bounds. For $`t=1`$, apply the exact count in [Section 4 of the edge proof](PROOF.md#4-joint-optimization) with $`q_i=p_i+d_i`$. This gives

```math
 e\le t_r(n+k)-kn-\binom{k}{2}+k-(6k-10b).
```

Balanced $`q_i`$ in the proposed join attain the bound for large orders.

For the spectral problem take $`t=(r-2)/(r-1)`$, $`h=1-t`$ and $`c=(r-1)/r`$. Write $`w_i=k-d_i`$ and $`\eta_i=p_i-N/r`$. In the [spectral expansion](SPECTRAL.md#1-expansion-through-the-first-size-dependent-term) the variable part of the coefficient of $`1/N`$ is

```math
 -c\|\eta-tw\|^2-2(k-t^2A+M-tJ)
```

up to a constant, since $`\sum_i d_i^2=2k+2A`$. The expansion uses only the bounded description and the equality conditions from Section 1. For each unit of excess $`A-(k-b)`$ the proposed join gains at least $`2h(1+t)`$ in the second term. Its balanced vector $`w`$ costs at most $`2cth`$ per unit in the first term by the [rounding argument](SPECTRAL.md#2-why-the-proposed-blocks-win). Indeed each balancing transfer decreases the squared norm by at least two, and matching the transfer on the size lattice with probability $`t`$ increases the expected squared residual by only $`2th`$. Since $`1+t\gt ct`$, equality requires balanced degrees and equality in every component bound. Uniformity of the expansion on finitely many descriptions suffices for this comparison.

All components are therefore paths of two or three edges and Section 3 forces their blocks. Among balanced sizes the larger sizes go first to ends, where $`w_i`$ is larger. These are all minimizers of the squared residual by the same rounding argument, since the target coordinates differ by less than one. The resulting $`q_i`$ are balanced too, proving simultaneous edge extremality.

## 6. Resolvent comparisons for the final ties

Use the [block resolvent](SPECTRAL.md#3-comparing-the-remaining-ties), with $`z=1/\lambda`$, $`g=p/(\lambda+p)`$, $`B=1-g`$. A subscript gives the enlarged parts and 0 denotes none. Reflection of $`Q`$ interchanges its ends and also its middle parts. The additional comparisons are

```math
 \begin{aligned}
 Q_1-Q_0-D_1+D_0&=4B^3z^3+O(z^4),
 \\ 2Q_1-Q_{14}-Q_0&=2B^4z^4+O(z^5),
 \\ Q_{124}-Q_{14}-D_{123}+D_{13}
   &=2B^2(g^2-3g+3)z^3+O(z^4),
 \\ Q_{1234}+Q_{14}-2Q_{124}&=2B^4z^3+O(z^4).
 \end{aligned}
```

For these identities take the four ordinary cells in order followed by the ten other cells in row order in Section 4 and then $`a,b,c`$. Use the same coefficient formula $`v^T L(-WL)^{j-1}v`$ as for the three-part block. The [exact calculation](verify.py) checks the leading terms and lower-order zeros at six distinct inputs, sufficient for the polynomial degrees at most five.

All displayed leading coefficients are positive at $`g=1/r`$. The first two lines and the earlier comparisons of fourth order within $`D`$ show that both end gains in $`Q`$ exceed either end gain in $`D`$, and the first end gain in $`Q`$ exceeds the second. The earlier comparison for $`D`$ then gives part one before part three, spreading the first enlargement across all such blocks. The last two lines give both middle gains in $`Q`$ priority over the middle gain in $`D`$, and the second middle gain in $`Q`$ exceeds the first. Thus one completes these pairs before starting another. This gives precisely the construction stated above and proves uniqueness up to isomorphism.
