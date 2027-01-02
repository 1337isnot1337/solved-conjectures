# All prescriptions extend at a bipartite nine-port cap

Let $`G`$ be a simple graph with a root $`z`$ of degree nine, all ordinary vertices of degree five, and every cut with at least two vertices on each side of width at least eight. Suppose $`G-z`$ is bipartite. **Every balanced prescription of the directions of the nine root edges extends to a modulo-three orientation of $`G`$.** Consequently its boundary tensor has all 85 projective states in its support. It contracts positively with any opposite shore having at least one state, under every bijection of the ports.

The [earlier four-plane argument](AT-MOST-THREE-EXCEPTIONS-AT-A-BIPARTITE-NINE-PORT-CAP.md) left at most three possible exceptions. Its matching argument for the other prescriptions reduces the question to a triple of ordinary-to-root edges in the larger color class. We prove that every such triple extends with exactly one exceptional vertex in a matching constructed in the reverse direction.

## The matching for a prescribed triple

Write $`A,B`$ for the larger and smaller ordinary classes. Their orders differ by one, and they own seven and two ports respectively. Up to reversing every edge, either all nine point away from the root or exactly three point towards it. The [pure prescription](BIPARTITE-INTERIORS-AT-NINE-EQUAL-PORTS.md) and [all triples meeting the smaller class](AT-MOST-THREE-EXCEPTIONS-AT-A-BIPARTITE-NINE-PORT-CAP.md#which-triples-are-supplied-by-an-ordinary-matching) are already settled.

Fix the target triple $`I\subset A`$ of three marked owners and write $`O`$ for the other four marked $`A`$ owners. We seek ordinary edges directed from $`B`$ to $`A`$, using each $`B`$ vertex exactly once. Each $`A`$ vertex outside $`O`$ needs one incoming ordinary edge, while the four $`O`$ vertices already receive their own root edge. At a single exceptional $`x\in A`$ prescribe three additional incoming edges. The resulting incoming degree in $`A`$ is one or four, and every $`B`$ vertex has outgoing degree one. This realizes the target. The two $`B`$ root edges both point from the root towards $`B`$.

Take $`U=A\setminus O`$ as the baseline rows with neighborhoods in the available columns $`B`$. For a nonempty $`S\subseteq U`$ let $`t=|S\cap I|`$. The width of $`S\cup N(S)`$ equals $`5(|N(S)|-|S|)+2t`$, by counting its internal edges at $`S`$. The complement contains $`O`$ and $`z`$. Since $`t\le3`$, every such row set has at least one more neighbor than rows. Hall's theorem matches $`U`$ and permits any one column to be avoided. Its dual transversal matroid on $`B`$ is loopless of rank three, with rank function
```math
 \rho(C)=\min_{S\subseteq U}(|N(S)\cup C|-|S|),\qquad |B|=|U|+3.       \tag{RT1}
```
This formula follows by applying the deficiency form of Hall's theorem after removing $`C`$. If any $`x\in A`$ has $`\rho(N(x))=3`$, the ordinary rows and three extra slots at $`x`$ can be matched to distinct columns. Indeed a basis of three columns in $`N(x)`$ can be omitted from a matching of $`U`$ and then used for the three slots, even when $`x`$ is itself a baseline row. Orient by this matching. We prove that such an $`x`$ always exists.

For any flat $`F`$ let $`B_F`$ denote all its physical columns, and $`U_F`$ all baseline rows with neighborhoods in $`B_F`$. Then
```math
                         |B_F|-|U_F|=\rho(F).                           \tag{RT2}
```
In (RT1) for $`B_F`$ a minimizing $`S`$ cannot have a neighbor outside the flat, since adding that column would leave the rank unchanged. Thus $`S\subseteq U_F`$, and taking all of $`U_F`$ shows equality. Below, a line and a plane mean flats of ranks one and two respectively.

## Counting losses when plane row groups are disjoint

Suppose for contradiction that every neighborhood has rank at most two. A row has at least four distinct neighbors by simplicity. A line with more than one physical column has, by (RT2), one more column than baseline rows and a nonempty row set. The cut of those rows and columns has width $`5+2|I\cap U_F|`$. The width bound forces at least two of the three target owners into its rows. Two different lines have disjoint columns and disjoint row sets. Hence there is at most one such line, denoted $`L`$ when it exists.

Use all planes spanned by actual rank-two neighborhoods. First suppose either there is no line $`L`$, or exactly one of these planes contains $`L`$. In both cases group all rows by their plane, assigning the possible rank-one rows to that unique plane. The baseline rows in each group are exactly $`U_F`$. All columns are covered since each has ordinary neighbors, and the row groups partition $`A`$. Write $`k_i,t_i`$ for the numbers of omitted owners in $`O`$ and target owners in $`I`$ in group $`i`$. By (RT2) its full physical shore consisting of the rows and all its columns has width
```math
                         10-3k_i+2t_i.                                 \tag{RT3}
```
Indeed it has two more columns than baseline rows, plus $`k_i`$ additional rows, and $`k_i+t_i`$ root incidences at rows. This computation already counts any root edges at its columns.

Assign each column to a containing group with the largest number of its ordinary incident edges to the group's rows, breaking ties arbitrarily. A losing group has at most two of these edges, as the groups' rows are disjoint and the column's total degree is five. Removing that column from its shore therefore decreases the width by at least one. These changes add since columns form an independent set. Every group retains at least two baseline rows: it has at least four distinct columns supporting a generating row and (RT2) gives two fewer baseline rows than columns. The complement contains the root and a column outside the plane. Thus the width after all losses is still at least eight. Summing (RT3), the losses are at most $`2n-3|O|+2|I|=2n-6`$ for $`n`$ planes. But the initial total number of columns, counted with multiplicity, is $`|U|+2n`$, and exactly $`|B|=|U|+3`$ are retained. The actual loss is $`2n-3`$, a contradiction.

## A parallel class cannot feed two different planes

It remains to prove that any existing $`L`$ is contained in exactly one plane spanned by a rank-two row neighborhood. Temporarily keep all its columns together with every row, baseline or omitted, whose neighborhood lies on $`L`$. Denote the number of its target rows by $`t_0\ge2`$, of its omitted rows by $`k_0`$, and of its $`B`$ root owners by $`r`$. Its column count exceeds its baseline row count by one. Its width $`5-3k_0+2t_0`$ is at least eight, giving $`k_0\le1`$. There are exactly
```math
                        D=5+t_0-4k_0-r                                 \tag{RT4}
```
ordinary edges from rows outside this line group into its columns. This follows by subtracting the internal degrees of its baseline and omitted rows and its $`r`$ root links from the total column degree. In particular $`1\le D\le8`$. Any outside row sending such an edge spans a plane containing $`L`$, so there is at least one such plane.

Let $`J`$ be the number of generated planes avoiding $`L`$ and $`K`$ the number containing it. Partition the remaining rows by the plane their neighborhoods span. For each plane use only its columns outside $`L`$. A plane avoiding $`L`$ still has two more columns than baseline rows. A plane containing $`L`$ now has just one more, by subtraction in (RT2). In the latter let $`D_i`$ count its rows' ordinary edges into $`L`$. Their sum is $`D`$. Before assigning the off-line columns to their winning groups as above, the respective widths are
```math
        10-3k_i+2t_i,\qquad 5-3k_i+2t_i+2D_i.                         \tag{RT5}
```
The last term counts the row edges now going into the separate line block, each reducing the internal edge count by one.

As before the number of losses of each group is at most its initial width minus eight if it contains at least two rows. The other possibilities occur only for planes containing $`L`$. A lone baseline row has two off-line columns. Its degree into $`L`$ is at least $`3-t_i`$, so its width in (RT5) is at least eleven and its two possible losses are within the allowance. A lone omitted row has one off-line column and has four ordinary neighbors. It must use that column and have exactly three edges into $`L`$. Its initial width is eight and it can lose at most one column. Let $`e`$ count these lone omitted groups. They satisfy $`3e\le D\le8`$.

The off-line column count before assigning winners is $`|U|-|U_L|+2J+K`$, whereas exactly $`|B|-|B_L|`$ columns remain. Hence the total loss is $`2J+K-2`$. From (RT5), the preceding allowances, and $`\sum k_i=4-k_0,\ \sum t_i=3-t_0`$, it follows that
```math
 \begin{aligned}
  2J+K-2 &\le 2J-3K-3(4-k_0)+2(3-t_0)+2D+e,
       \\ 4K &\le 6-5k_0-2r+e .
 \end{aligned}                                                        \tag{RT6}
```
The second line substitutes (RT4). As $`e\le2`$ and $`K\ge1`$, the only alternative to $`K=1`$ is $`K=2,\ e=2,\ k_0=r=0`$. In that alternative both planes containing $`L`$ consist off the line of a lone omitted row. Together they send exactly six edges into $`L`$, contrary to $`D=5+t_0\ge7`$. Therefore $`K=1`$. The preceding disjoint-row count now applies with the line absorbed into this unique plane and finishes the proof.

The construction finds the orientation by matching alone. For each possible exceptional $`x`$ try three copies of its ordinary neighborhood alongside the baseline rows, retaining any perfect matching. This gives a polynomial algorithm and the claimed single exceptional vertex for every triple on the larger side. Reversing the output covers the complementary prescriptions. The theorem concerns a bipartite ordinary interior and the stated cut hypothesis; general nine-port caps and the fine signatures of larger bipartite leaves remain open.

## The one-switch bound is sharp

Count a switch as a departure from selected degree one at an ordinary vertex, after choosing which of the two directions across the bipartition counts as selected. Thus changing the matching direction exchanges the degree-one and degree-four conventions. The pure prescription uses a single smaller-class exception in its [bipartite matching](BIPARTITE-INTERIORS-AT-NINE-EQUAL-PORTS.md), and triples meeting the smaller class use no switches. The theorem supplies one larger-class exception for each remaining triple. Consequently every fine state needs at most one switch after choosing the direction, and none requires a pair of opposite-color switches in this setting.

For a mixed prescription where zero switches fail, take ordinary vertices $`a_0,\ldots,a_7`$ and $`b_0,\ldots,b_6`$. Include every edge from $`a_0,\ldots,a_4`$ to $`b_0,b_1,b_2`$ and every edge from $`a_5,a_6,a_7`$ to $`b_3,\ldots,b_6`$. Add the six edges with index pairs
```math
               (0,3),(1,4),(2,5),(3,6),(4,5),(4,6).
```
Join the root to the seven $`A`$ vertices other than $`a_4`$ and to $`b_3,b_4`$. Every ordinary vertex is quintic. The [exhaustive cut and matching verifier](verify_bipartite_nine_port_caps.py) gives minimum nontrivial cut width eight. Give $`a_0,a_1,a_2`$ the three ordinary-to-root signs. A forward default matching would have to match $`b_0,b_1,b_2`$ to just $`a_3,a_4`$. In the reverse convention there are only four baseline $`A`$ rows for seven $`B`$ columns, so a uniform reverse matching is also impossible. A one-switch orientation is explicit. In order from $`b_0`$ through $`b_6`$, send their respective outgoing edges to $`a_0,a_0,a_0,a_0,a_1,a_2,a_4`$ and direct every other ordinary edge from $`A`$ to $`B`$.

The smallest possible caps have seven $`A`$ and six $`B`$ vertices, plus the root. Every $`A`$ vertex then misses exactly two $`B`$ neighbors. Recording these two-element sets as a multiset determines the cap up to permutations within the two marked and four unmarked $`B`$ vertices. The verifier exhausts the 14 resulting isomorphism classes, checks every nontrivial cut and constructs all $`14\cdot85=1190`$ projective prescriptions. All 35 larger-class triples in each such cap already admit the direct matching. The example above is therefore of minimum order for a mixed prescription requiring a switch.
