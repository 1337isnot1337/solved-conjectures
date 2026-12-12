# The order with two fixed positions in uniformity seven

Use [the sparse estimate](two-sparse.md) for $`q=6`$ and $`x_0\le x\le 41/10`$. Here
```math
 C=29,\quad Z=36+x,\quad G=1+\eta x,\quad T=6+(1-\eta)x,
 \qquad 5T\ge Z=C+T+G.
```
Use rates $`0,0,a,c,c,c,0`$, where
```math
 c=(C-T-G)/4,\qquad a=c+G,\qquad E=Z-C+a=T+G+a .
```
The larger first positive rate gives $`2(C-2c)=Z`$. We record the other estimates used below,
```math
 \begin{aligned}
 &E\le2T,\qquad E\le T+2c,\qquad C-a>Z/2,\qquad Z-3T>2G,
 \\&3(T+c)\ge Z,\qquad 4T+2a\ge Z,\qquad 4G\le T,\qquad
 2(C-a)-a>Z,
 \\&Z-3T-2a\le a,\qquad 3T+c-2a>E,\qquad
 3T-2(Z-3T-2a)>E .
 \end{aligned}
 \tag{1}
```
All are affine comparisons in x, obtained by substituting $`x_0=6/(4-5\eta)`$ and $`41/10`$ at the endpoints with $`\eta=1/(100\cdot6^4)`$.

Call a position y exceptional if $`W(V\setminus\{y\})\lt E`$. We write a set as the concatenation of its elements or disjoint subsets.

## Starting with all exceptions

Take a pair P containing every exception. Suppose among the other five positions at least three have increment at most T over P and at most one has increment above $`Z/2-G`$ over P. Apply the [score rule](two-sparse.md) from step three.

One-step failures are excluded by the terminal bounds. For a score run of length two starting after step three, (4) of the score argument gives a cost strictly above $`2(C-2c)=Z`$. Starting at step three would require two positions with increment above $`C-a-c=Z/2-G`$ over P. Indeed any score from a longer prefix demands an actual increment above $`C-c`$, which together with the first increment above $`Z/2-G`$ would exceed Z. Length three is impossible by $`3(T+c)\ge Z`$. Length four requires at least two of the selected positions with increments at most T over P, so their positive scores must come from a later prefix and each costs more than $`T+a`$. This is impossible by $`4T+2a\ge Z`$.

When there are no exceptions the closure argument in [the general two-fixed-position lemma](two-fixed.md) supplies a pair P with at least three such low increments. It works for seven positions since two sets omitting at most two each still intersect in at least two positions. If two positions y,z have increments above $`Z/2-G`$ over P, then $`W(P)\lt2G`$ and $`W(Pyz)>Z-2G`$. If $`W(yz)\ge2G`$, start with y,z. The three positions outside $`Pyz`$ have increment below $`2G`$ there, and two increments over y,z above $`Z/2-G`$ would exceed the remaining weight. Otherwise all singletons of $`Pyz`$ weigh less than $`2G`$. Start with two positions outside $`Pyz`$. Every increment over this new pair is below $`4G`$ by supermodularity, since the total weight gained upon adjoining the complement to $`Pyz`$ is below $`2G`$. This proves the claim without exceptions.

## Prescribing an exception

When there are one or two exceptions fix an exception y. Take z the other exception if present and otherwise any other position. Call u among the remaining five eligible if $`W(y\mid zu)\le C-a`$. With no eligible position, minimizing $`W(u\mid yz)`$ gives
```math
 C-a\lt W(yz)+(Z-W(yz))/5 .
```
Thus $`Z-W(yz)\lt5E/4\lt3T`$. We can start with y,z since at least three increments are low, and $`W(yz)>2G`$.

For eligible u start with $`P=zu`$, force y third and use scores from step four with prefix index starting at two. Suppose this fails. A failure from prefix two at step four is impossible because an increment over P excluding y is below $`E\le T+2c`$. All single increments from later prefixes obey the one-step caps. As in the general lemma the score run ending at the failure has length at least two. If its steps all use scores from prefixes of length at least three, the previous comparisons exclude failure. This also holds for any run starting later than step four. Consequently the run starts at step four and one position t uses a score from prefix two. There can only be one since $`W(V\setminus\{y\})\lt E\le2T`$.

* For length two, $`W(t\mid P)>T+c`$ and the other step costs more than $`T+a+c=Z/2`$. Hence $`W(Py)\lt a`$ and $`W(Pyt)\lt Z/2`$.
* For length three, $`W(t\mid P)>T`$ and the two other steps each cost more than $`T+a`$. Thus $`W(Py)\lt Z-3T-2a\le a`$ and $`W(Pyt)\lt Z-2(T+a)\lt C-a`$.

For the upper bounds on $`W(Pyt)`$ we may move t to the beginning of the run. The other increments retain the displayed lower bounds. In fact their scores come from prefixes of length at least three. For the first such step the score is already available over $`Py`$ or $`Pyt`$, and if t is moved earlier the prefix at any other step can only increase. In both cases t is eligible.

If every eligible start failed then $`W(yz)\lt a`$, so at most one of the five positions is ineligible. Indeed two ineligible positions would give weight above $`2(C-a)-a>Z`$ upon adjoining both to y,z. Form a graph on the at least four eligible positions by joining each u to a corresponding t as above. Each edge ut has $`W(zut)>T`$. No two edges are disjoint since $`W(V\setminus\{y\})\lt2T`$. A graph with this property and no isolated vertices on at least four vertices is a star, as a triangle precludes further edges.

Let v be its centre. If the start with $`u=v`$ has a length two failure, one incident edge has weight with z above $`T+c`$ and $`W(zv)\lt a`$. Taking that edge and two more, supermodularity gives weight above $`3T+c-2a>E`$ outside y. For a length three failure we have $`W(zv)\lt Z-3T-2a`$, and three incident edges give weight above $`3T-2(Z-3T-2a)>E`$. These contradictions show that some eligible start succeeds.

## At least three exceptions

Choose the first three positions leaving at least three exceptions. Over those first three at most one increment is above T, since two would together omit an exception but cost more than $`2T`$. Choose two remaining exceptions of low increment over the three for the final pair. Choose a remaining position with increment at most T over the first two for position five, which is possible by the same argument. Fill the remaining slot. Every required increment over an interval of positive rate is below E because an exception is omitted. The only caps that could be smaller are those for the last pair over prefixes through length three and for position five over prefixes through length two, already checked using the chosen low increments. This proves suitability.
