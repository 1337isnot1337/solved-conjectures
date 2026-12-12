# Repairing a color along the graph of pairs

Consider a finite hypergraph $H$ on $V$ with edges of size at least two covered by $k$ types. No two edges of one type meet in exactly one point. As in [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5), proper means no monochromatic edge. Write $G$ for the graph of the two-element edges, including isolated vertices. All statements below work for $k\ge 2$ of either parity. Neither saturation nor circuit elimination is needed.

## Repair lemma

Start with an arbitrary assignment of $k$ colors. Let $A$ be one color class, of color $a$. Suppose some independent set $T$ satisfies
```math
|T\cap B|\ge |A\cap B|
\quad\text{for every connected component }B\text{ of }G.
```
Then one can make color $a$ proper without creating any new monochromatic edge in any other color. This holds at every step, even if the other colors have defects initially. Each step is either a change of one vertex from $a$ to a different color, or a swap along an edge of $G$ involving color $a$.

**Proof.** For each component route one unit from each member of $A$ to distinct members of $T$ in that component. Allow paths of length zero. Among all such routings choose one with minimum total length $d$. Equivalently, use a minimum size directed multiset of arcs along pairs with outdegree minus indegree given by the indicator of $A$ minus the indicator of a set $T'$ contained in $T$, with equal numbers from $T'$ and $A$ per component. The equivalence follows by removing directed cycles, splitting the remaining flow into source-to-sink paths and accounting for common vertices with paths of length zero.

If an edge $E$ is entirely in $A$, take $x\in E\setminus T$. It has net supply one. Follow a directed path from $x$ to a net sink and take its first arc $uv$ leaving $A$. Some edge in $A$ contains $u$. For $u=x$ use $E$, and otherwise use the preceding pair on the path.

If $u$ can change to any other color without making a new monochromatic edge of that color, make the change. The quotas remain satisfied and $|A|$ decreases.

Otherwise every other color is blocked at $u$ by an edge through $u$ whose remaining vertices all have that color. Include the edge in $A$ through $u$ as a blocker of $a$. Blockers of different colors meet exactly in $u$, so the $k$ colors have disjoint nonempty sets of blocking types. Each set consists of one type. In particular the color $j$ at $v$ is blocked by the pair $uv$, and all its blockers contain $v$ because they have the type of that pair.

Swap the colors of $u,v$. No new edge can have color $j$ throughout, since it would have been a blocker at $u$ avoiding $v$. Only color $a$ can gain a defect. Deleting one copy of the arc $uv$ gives a feasible flow for the new class of $a$ with the same $T'$, so $d$ strictly decreases.

Recompute the routing after each step. The pair $(|A|,d)$ decreases lexicographically, proving termination.

## An exact test by partial coverage

With $k$ as above, $H$ is $k$-colorable if and only if there are a set $U$ properly colorable with $k-1$ colors and an independent set $T$ such that
```math
|U\cap B|+|T\cap B|\ge |B|
\quad\text{for every component }B\text{ of }G.
```
The two sets may overlap. Necessity follows by separating one color of a proper coloring. For sufficiency give $V\setminus U$ the last color and apply the lemma.

In particular, write $\alpha_d$ for the maximum size of a set properly colorable with $d$ colors, and $\alpha=\alpha_1$. If $G$ is connected this test becomes
```math
\alpha_{k-1}+\alpha\ge |V|.
```
The full coverage question can thus be tested by two independent maximizations. The proof does not require their optimizers to fit together.

## Consequences for a single hole

Suppose $H$ is uncolorable in $k$ colors and has a proper partial coloring omitting just $x$. For any class $C$ of this coloring, there is no independent set $T$ satisfying
```math
|T\cap B|\ge |C\cap B|+\mathbf 1_{x\in B}
\quad\text{for all components }B.
```
Indeed, putting $x$ in $C$ would meet the hypothesis of the repair lemma. As a special case, the profile of one color cannot dominate that of another everywhere and strictly at the hole component.

If $G$ is connected then every class has size $\alpha$, since a smaller class would admit the repair. Consequently
```math
|V|=k\alpha+1,\qquad \alpha_d=d\alpha\quad (1\le d\lt k).
```
The upper bound is immediate by splitting a partial coloring into independent sets, and the partial coloring with hole $x$ attains all the bounds. For instance a connected pair graph of even order rules out a one-hole obstruction for even $k$. For odd $k$ the one-factorization of the complete graph on $k+1$ vertices realizes the obstruction with $\alpha=1$.

The [matroid case](balance.md) proves the numerical conclusions without connectivity under a circuit hypothesis. The [block swap proof](README.md) uses a single type together with arbitrary prescribed blocks. Here the other types are unrestricted and transporting a color between positions sometimes requires changing a class size. Treating several colors in sequence would need a proof that the unused quotas survive these changes. The lemma by itself supplies no such guarantee. It leaves the unrestricted [even case](https://github.com/1337isnot1337/solved-conjectures/issues/842) open.

Written proof with author checks only. No independent review or formal verification.

## A bound for blocks of movable positions

Here is a different sufficient condition, using the same graph $G$ but no transport assumption. All logarithms are natural.

**Theorem.** Let $k\ge 6$ be even. Suppose the vertices are split into $b$ blocks of size $k$. Within each block, slides of a single hole along pairs can move it to any position and, on returning it to its initial position, realize at least the alternating group on the other $k-1$ tokens. Then $H$ has a proper $k$-coloring in each of the following regimes.

1. $b\le 2k-1$.
2. For an integer $0\le 2d\le k-2$,
```math
b\le 2k-1+d,\qquad
b k\binom{k-1}{2d}(4/k)^{k-1-2d}\lt 1.
```
3. Suppose also that each block contains a perfect matching of pairs. For any fixed
```math
0\lt c\lt \frac{3}{4\log 4},
```
it suffices that $b\le c k\log k$ and $k$ is sufficiently large depending on $c$.

The assertions apply to arbitrary edges in addition to the pairs. For example the slide hypothesis holds if within each block there is a two-connected graph of pairs other than a cycle, by [Wilson's puzzle theorem, Theorem 2](https://dmf.unicatt.it/paolini/lincei/2019/wilson.pdf#page=4). The exceptional graph there has odd order. One may also take blocks containing three edge-disjoint perfect matchings with connected union, by the [pair component argument](two-unrestricted.md#the-pair-components). Other edges, including pairs between blocks, are permitted. In particular the conclusion does not require the remaining types to have supporting matchings.

### One hole in a block

Suppose $H$ has no proper $k$-coloring. Keep fixed a graph of pairs within the blocks witnessing the hypotheses. Delete as many other edges as possible while preserving uncolorability, and assign each retained edge to one of its types. Call an edge a transversal edge if it uses at most one position per block. In particular no such edge belongs to the fixed graph. Each retained transversal edge $E$ has a coloring in which it is the only monochromatic edge. Call its color $a$. The coloring obtained by omitting a single position of $E$ is proper, with that position as a hole.

We recall the [array argument for slides](dense-blocks.md#sliding-and-the-labels-on-missing-pairs). In any proper coloring with one hole all $k$ colors have blockers there and their types are bijective. A hole can slide along any pair to its neighbor while preserving propriety, since all blockers of the neighbor's color contain that neighbor. In the block $U$ holding the hole, the $k-1$ tokens have distinct colors. Otherwise we could bring equal tokens onto a pair away from the hole using an even permutation. Denote their colors by $J$.

For an exterior coloring held fixed throughout these slides, the unique missing color can only be blocked from outside at each possible hole $w$ in $U$. Let $s_w$ be its blocking type. At $w$, a blocker of $j\in J$ must contain the representative of $j$ in the block, say at $z$. Otherwise putting $j$ at $w$ with the hole at $z$ would violate propriety. Thus its type depends only on $w,z,j$ and the exterior. In the square array at $w$ with rows $z$ and columns $j$, the same type cannot occur in different rows and different columns. Indeed the two assignments could be realized together by an even permutation, contradicting bijectivity. Each of the $k-1$ types other than $s_w$ must therefore fill one row or column by counting cells. An actual neighbor of $w$ gives a constant row, so all rows are constant. Consequently **each type other than $s_w$ can be made to block any prescribed color of $J$**.

Apply this to the coloring with sole defect $E$. In each block meeting $E$ the missing color when omitting its position in $E$ is $a$. Indeed the edge $E$ blocks $a$ without using a second position there. With this hole fixed we may freely apply even permutations of the other positions and restore the color $a$. The only defect is still $E$ since the set of vertices of color $a$ is unchanged. We can do this independently for all blocks meeting $E$.

Write $\mathcal B(E)$ for the blocks meeting $E$. The labels $s_w$ just obtained on them do not change under the last permutations. They depend only on the exterior positions of color $a$ for the block in question. For any transversal edge $L$ through a position $w$ in a block of $\mathcal B(E)$, if the type of $L$ differs from $s_w$, then

> The vertices of $L$ outside the blocks of $E$ must include all $k-1$ colors other than $a$.

To see this, fix such a color $j$. In the other blocks meeting $E$ arrange that $L$ avoids color $j$, which is possible since it takes at most one position per block. In the block of $w$, place the hole at $w$ and make the type of $L$ block $j$. The blocker and $L$ already share $w$, so they share another vertex. This vertex has color $j$ and is outside the blocks of $E$, as required.

In particular if transversal edges $E,F$ meet in exactly one position $x$, the type of $F$ differs from the type of $E$, which is $s_x$. We get the two bounds
```math
|\mathcal B(F)\setminus\mathcal B(E)|\ge k-1,\qquad
|\mathcal B(E)\setminus\mathcal B(F)|\ge k-1.
```
They need at least $2k-1$ blocks in total. In the absence of any such pair, all transversal edges constitute one type. We can color properly with distinct colors in each block by the [one-type theorem](README.md), which also handles the empty family. This suffices for every nontransversal edge.

### A random refinement

For each block in which two transversal edges meet in exactly one position, choose one such ordered pair $E,F$. Take the labels $s_w$ on this block from the corresponding coloring for $E$. The choices may vary from block to block. We can also use the same coloring to put labels on several blocks of $\mathcal B(E)$. Leave blocks with no such intersection unlabeled if desired.

Call a transversal edge good if it agrees in type with the labels at all its labeled positions. Two good edges meeting just at $w$ would have to agree in type there, which is impossible. Hence the good edges constitute one type. Pair up positions in each block as desired. By [Blázsik and Lemons, Theorem 1.4](https://arxiv.org/pdf/2406.12118v1#page=3), applied to the good edges and this matching, there is a proper two-coloring. If their one-intersection graph has no edges, greedy coloring with two colors suffices. The two halves of each block now have equal size.

Refine the two colors into disjoint palettes of $k/2$ colors. Independently for each block and half, use a uniformly random bijection to its palette. This keeps all good edges proper, as well as all nontransversal edges. For each final color its position is uniform in the corresponding half in each block and independent from block to block.

### A finite bound by moving a second hole position

Fix one of the choices $E,F$ with common position $x$, using the coloring with sole defect $E$. Put
```math
q=b-|\mathcal B(E)|,\quad
s=|\mathcal B(F)\setminus\mathcal B(E)|,\quad
e=s-(k-1).
```
Under $b\le 2k-1+d$ we have $k-1\le s\le q\le k-1+d$. Let $J$ consist of the colors other than $a$. Let $h$ count the colors of $J$ occurring just once among the $s$ indicated positions of $F$. Then $h\ge k-1-e$, since each repeat costs at least one of the $e$ extra positions. For such a color $j$ let $y_j$ be its unique position on this part of $F$, let $D_j$ be its block and let $Y_j$ be all positions of color $j$ in $D_j$.

We claim that $|Y_j|\le 2$ and that, keeping $Y_j$ and all positions of color $a$ fixed, we can apply any even permutation to the remaining positions of $D_j$. Indeed put the hole at $x$ and make the type of $F$ block $j$, avoiding color $j$ on the other positions of $F$ in the blocks of $E$ as above. **Every** blocker of $j$ now contains $y_j$, by its intersection with $F$. Move $j$ to $x$ and leave $y_j$ as the hole. In $D_j$ the other $k-1$ tokens are distinct. This gives the bound and permits the permutations by slides with the hole returning to $y_j$. Put the hole back at $x$ and return color $j$ to $y_j$. Its class is exactly as before the excursion. Restore $a$ at $x$, preserving $E$ as the sole defect. Undo the preliminary permutations in the blocks of $E$ by the same freedom as before. These changes in the different $D_j$ can be performed independently. There are always at least $k-3\ge 3$ positions to permute in $D_j$ after fixing the indicated colors.

Consider a transversal edge $L$ disagreeing at any label obtained from this $E$ on its blocks. Its exterior positions must still see all of $J$ after the permitted permutations. For each color in $J$ separately, the positions not fixed in the $D_j$ can avoid that color on $L$ by transitivity. The fixed positions in those blocks have color $a$ or belong to $Y_j$. The $q-h$ other exterior blocks can supply at most $q-h$ colors on $L$. Consequently $L$ must meet at least
```math
(k-1)-(q-h)\ge k-1-2d
```
distinct sets $Y_j$, since $q-h\le d+e\le 2d$.

For any fixed final color, the chance that its positions meet any one $Y_j$ is at most $4/k$. The $Y_j$ lie in separate blocks. Taking a union bound over subsets of $k-1-2d$ sets and over the at most $b$ label choices and $k$ final colors proves assertion 2.

For the endpoint $b=2k-1$, take one conflicting pair $E,F$. The blocks of $E,F$ together cover all blocks and have only the block of $x$ in common. Use the labels obtained from $E$ on its blocks and those from $F$ on the rest. We now have just two collections of $k-1$ sets from the argument above, one in the blocks outside $E$ and one in the blocks outside $F$. All $2k-2$ sets are in different blocks. When choosing the matching for the random refinement, pair the two positions of each set of size two. Each set is now hit by any given final color with probability at most $2/k$. The probability of a bad edge is at most $2k(2/k)^{k-1}\lt 1$. Together with the bound on the union of two conflicting edges, this proves assertion 1.

### Many blocks by counting missing colors

For assertion 3 keep just one recorded exterior coloring for each labeled block, as in the random refinement. When estimating missed colors we only use the exterior blocks of its edge $E$. Every recorded color occupies at most $k/2$ positions in each such block $D$, by its perfect matching of pairs. The sole defect $E$ does not lie in $D$.

We can choose the matchings for the random refinement so that in **either** half, for **every** recorded exterior block and color, the proportion occupied by that color is at most $3/4+o(1)$. Here is a uniform bound. Pad its set of positions arbitrarily to a set of size $k/2$ in that block. In a uniformly random perfect matching the expected number of pairs inside this set is
```math
\frac{\binom{k/2}{2}}{k-1}=\frac{k}{8}+O(1).
```
Generate the matching by taking successive pairs in a uniform random permutation. Exposing one position at a time, the conditional expectations of this count have increments of absolute value at most two. Indeed the completions for any two choices of next entry correspond by a transposition, changing at most two pairs. By the Azuma inequality, the chance of falling below the mean by more than $k^{2/3}$ is at most $\exp(-k^{1/3}/8)$. There are at most $b^2 k$ sets to consider. The union bound proves the existence of matchings simultaneously meeting all the bounds. In any split separating their pairs, each internal pair keeps one of the padded positions out of each half. This proves the asserted proportion.

Fix a recorded coloring and a final color. For each exterior block $D$ the random position of the final color displays a recorded label, with probabilities $p_{Dj}$ for $j\in J$. The trials are independent. Write $\rho=3/4+o(1)\lt 1$ for the common upper bound and $\lambda=-\log(1-\rho)/\rho$. For a label $j$, the probability $u_j$ that it is absent satisfies
```math
u_j=\prod_D(1-p_{Dj})\ge \exp\left(-\lambda \sum_D p_{Dj}\right)
```
by the chord bound for $\log(1-p)$. Since the probabilities for $J$ in any trial sum to at most one, convexity gives
```math
\sum_{j\in J} u_j\ge (k-1)\exp\left(-\frac{\lambda b}{k-1}\right).
```
This is at least $k^\eta$ for some fixed $\eta>0$ and all sufficiently large $k$, since $\lambda\to (4/3)\log 4$.

The probability of seeing every label of $J$ is at most the product of their individual appearance probabilities. Indeed conditioning on absence of one label can only help all other specified labels appear. One can resample just the trials displaying the excluded label from their conditional distributions on its complement. Thus requiring that label to appear instead can only hurt the event that all the others appear. Induction gives the product bound. It is at most
```math
\prod_{j\in J}(1-u_j)\le\exp(-k^\eta).
```
The necessary condition for a disagreeing edge is therefore avoided simultaneously over at most $bk$ choices with positive probability. This proves assertion 3.

### Scope

The theorem uses the freedom of a hole on whole blocks of size $k$. It does not establish such a partition in a general counterexample, nor does the last argument treat arbitrarily many blocks at fixed $k$. The [general problem](https://github.com/1337isnot1337/solved-conjectures/issues/842) remains open here. This is a written argument with author checks only.
