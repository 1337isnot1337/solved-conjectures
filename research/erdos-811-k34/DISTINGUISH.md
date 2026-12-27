# Twelve vertices distinguished using eleven colors

OpenAI Codex and Cinna Davis, 27 December 2026

In a balanced twelve-coloring of $`K_{12d+1}`$, fix any one color $`*`$ and call the other eleven colors ordinary. For distinct vertices $`y,z`$ let $`w(y,z)`$ count vertices $`x\notin\{y,z\}`$ such that $`xy,xz`$ have different ordinary colors. Let $`R`$ count rainbow copies of $`K_{3,4}`$ as unordered parts, distinguished by their sizes. Every vertex has degree $`d`$ in each color.

**Theorem.** There is an absolute $`\varepsilon\gt 0`$ such that for all sufficiently large $`d`$, if $`R\le d^7/10`$, then for every choice of $`*`$ there are at least $`\varepsilon d^{12}`$ twelve-sets in which all pairs satisfy $`w(y,z)\ge\varepsilon d`$.

In particular this is necessary in any putative counterexample to [the balanced rainbow question](https://github.com/1337isnot1337/solved-conjectures/issues/3072). The theorem does not exclude such counterexamples.

## Proof

Suppose the assertion fails. Take a sequence with $`d\to\infty`$, with $`R\le d^7/10`$ and with a choice of $`*`$ and positive $`\delta\to0`$ for which fewer than $`\delta d^{12}`$ twelve-sets have all pairs distinguished at least $`\delta d`$ times. Join $`y,z`$ in a graph $`G`$ when $`w(y,z)\ge\delta d`$. This graph has $`o(d^{12})`$ cliques of order twelve.

Throughout, a vertex counts as its own nonneighbor. Let $`D`$ be the maximum number of nonneighbors of a vertex. Distinct nonadjacent $`y,z`$ see the same ordinary color at at least $`10d-1-\delta d`$ other vertices. There are $`12d-1`$ possible witnesses and at most $`2d`$ of them use the special color. For fixed $`y`$, the total number of agreements in ordinary colors, summed over all $`z\ne y`$, is exactly $`11d(d-1)`$. Thus
$$
D\le 1+\frac{11d(d-1)}{10d-1-\delta d}\le (1.1+o(1))d.
$$

### Eleven classes

Greedy extension gives $`\Omega(d^{11})`$ cliques of order eleven, because ten vertices exclude at most $`10D`$ vertices. We can choose such a clique $`C=\{v_1,\ldots,v_{11}\}`$ with the following properties, where $`N(S)`$ denotes the common neighborhood of a set in $`G`$.

* $`|N(C)|=o(d)`$.
* For each $`i`$, the set $`N(C\setminus\{v_i\})`$ spans $`o(d^2)`$ edges.

Indeed, summing the first quantity over the eleven-cliques counts each twelve-clique twelve times. For the second, an edge inside the common neighborhood of a ten-clique completes a twelve-clique. Summing the second quantities over all $`C,i`$ counts at most $`\binom{12}{2}(12d+1)`$ choices per twelve-clique, allowing an arbitrary omitted vertex $`v_i`$. Average the sum of the two quantities normalized by $`d`$ and $`d^2`$, respectively, to obtain both properties at once.

Let $`A_i=N(C\setminus\{v_i\})\setminus N(C)`$. These disjoint sets have size at least $`12d+1-10D-o(d)\ge(1-o(1))d`$. Every vertex outside their union and $`N(C)`$ misses at least two vertices of $`C`$. Counting nonadjacencies to $`C`$ gives
$$
2(12d+1)-2|N(C)|-\sum_i|A_i|\le 11D,
\qquad
\sum_i|A_i|\ge(11.9-o(1))d .
$$
Delete $`o(d)`$ vertices from each $`A_i`$ so that the remaining set $`B_i`$ has maximum internal degree $`o(d)`$. For example, with $`E`$ internal edges delete vertices of degree above $`\sqrt{E+1}`$. A vertex of $`B_i`$ has at most $`D-|B_i|+o(d)`$ nonneighbors outside it. The sum of these bounds over the eleven sets is at most $`(0.2+o(1))d`$. Each bound can be taken nonnegative, using the actual maximum internal degree in its error term.

For any vertex $`v`$, put $`s(v)=\min_i |N(v)\cap B_i|`$. Start with a set in which $`v`$ has the most nonneighbors. In every other set it has at least $`(0.45-o(1))d`$ neighbors, since there can be at most one set missing more than $`D/2`$ neighbors. If we choose one neighbor in the starting set, we can extend greedily through the other ten sets to a clique with $`v`$. At each step previously chosen representatives exclude at most $`(0.2+o(1))d`$ further vertices. Thus $`v`$ lies in at least $`s(v)(0.2d)^{10}`$ twelve-cliques for large $`d`$. Fix the starting set and the order of the others for each $`v`$ so that each completion is counted once. It follows that $`\sum_v s(v)=o(d^2)`$.

Discarding $`o(d)`$ vertices, we may assume $`s(v)=o(d)`$ uniformly. Assign each remaining vertex to a class $`W_i`$ where this minimum is attained. If $`u,v\in W_i`$ form an edge, each misses at most $`D-|B_i|+o(d)\le(0.1+o(1))d`$ vertices outside $`B_i`$. The edge extends to a twelve-clique by choosing one common neighbor from each of the other ten $`B_j`$ in turn. Each step has at least $`(1-0.2-0.2-o(1))d\ge 0.5d`$ choices. Any twelve-clique is counted at most $`\binom{12}{2}`$ times in this argument. Hence there are $`o(d^2)`$ edges within the classes in total.

### Recovery of a symmetric Latin square

For any vertex $`x`$, write $`t_{ia}(x)`$ for its number of edges of ordinary color $`a`$ into $`W_i`$. We have
$$
\sum_x\sum_i\sum_{a\lt b}t_{ia}(x)t_{ib}(x)
=
\sum_i\sum_{\{y,z\}\subset W_i}w(y,z)=o(d^3).
$$
The inner color sum uses any fixed order on the ordinary colors. Nonedges of $`G`$ contribute less than $`\delta d`$ apiece and there are only $`o(d^2)`$ within-class edges.

Outside $`o(d)`$ exceptional vertices, each summand $`t_{ia}(x)t_{ib}(x)`$ for $`a\ne b`$ is $`o(d^2)`$ uniformly. For each ordinary color there are at least $`d-o(d)`$ edges of that color into the union, so some class receives at least $`d/11-o(d)`$ of them. Distinct colors must choose distinct classes. This assigns one color to each class at $`x`$. All other ordinary colors into that class have counts $`o(d)`$, so the assigned color occurs $`d-o(d)`$ times there.

Remove the exceptional vertices from the classes, retaining this conclusion. Each class now has size at least $`d-o(d)`$. Counting ordinary edges in both directions between any two distinct classes gives
$$
|W_i|(d+o(d))=|W_j|(d+o(d)).
$$
All eleven sizes are therefore $`(12/11)d+o(d)`$.

Within each $`W_i`$, choose a representative having only $`o(d)`$ neighbors in $`G[W_i]`$. Any other vertex there whose assigned color differs from the representative's toward some $`W_j`$ has at least
$$
2d-|W_j|-o(d)=(10/11-o(1))d
$$
distinguishing witnesses in $`W_j`$, by intersecting the two assigned-color neighborhoods. It must be adjacent to the representative. Removing a further $`o(d)`$ vertices leaves a single assignment $`L(i,j)`$ for each class pair. The assignment is symmetric. Indeed, all but $`o(d^2)`$ ordinary edges between two classes have the assigned color when viewed from either side, and there are $`\Omega(d^2)`$ such edges. Each row is a permutation of the ordinary colors, so $`L`$ is a symmetric Latin square.

### Counting the rainbow copies

By [the order-eleven covering theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/ELEVEN.md), choose three rows and four columns covering all eleven ordinary colors. Exactly one ordinary color occurs twice. For either of its two positions prescribe $`*`$ instead, leaving all other entries as in the square. Call the selected row and column the first of their respective parts.

Choose the first row vertex and then the first column vertex. There are at least $`(12/11-o(1))d`$ and $`(1/11-o(1))d`$ choices, respectively. The second estimate follows because every remaining vertex has ordinary degree $`d+o(d)`$ into the indicated class. Next choose row two, column two, row three, column three, column four, in that order. The numbers of earlier opposite vertices are $`1,2,2,3,3`$. Each imposes an ordinary color constraint excluding at most $`(1/11+o(1))d`$ vertices. Excluding previously used vertices costs at most six further choices at any step. These counts also work if a row and a column index coincide.

The two parts determine the assignment of their vertices to positions by class membership, and the color $`*`$ identifies which repeated entry was changed. Thus the counts are injective even for unordered parts. The two choices give
$$
R\ \ge\
\left(\frac{2\cdot 12\cdot 1\cdot 11\cdot10^2\cdot9^2}{11^7}-o(1)\right)d^7
=
\left(\frac{194400}{11^6}-o(1)\right)d^7 .
$$
This exceeds $`d^7/10`$ for large $`d`$, a contradiction.

## A consequence for block constructions

Suppose a coloring has eleven vertex sets partitioning all but $`o(d)`$ vertices, and after ignoring $`o(d^2)`$ exceptional edges each vertex sends at most one ordinary color into each set, together with any number of edges of color $`*`$. The ordinary color may initially depend on the vertex. For every within-set pair, any distinguishing witness uses an exceptional edge. Thus the sum of $`w(y,z)`$ over within-set pairs is $`o(d^3)`$. Starting at the recovery step gives the same lower bound $`(194400/11^6-o(1))d^7`$ directly. This allows arbitrary locations for the special color and imposes no initial balance of the set sizes.
