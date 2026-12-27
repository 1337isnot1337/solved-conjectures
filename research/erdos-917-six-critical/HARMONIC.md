# Almost complete cuts in six-critical graphs

Call a graph six-critical if it has chromatic number six and deleting any edge makes it five-colorable. Isolated vertices are allowed.

**Theorem.** Let $`A_0,B_0`$ partition a six-critical graph $`G`$. Write $`M`$ for the number of missing edges across the cut and set $`d=\lfloor\sqrt M\rfloor+1`$. If each side has size at least $`10d`$, then

```math
 e(G[A_0])\le 9d|A_0|,\qquad e(G[B_0])\le 9d|B_0|.
```

In particular, if both sides have linear order and $`M=o(n^2)`$, then

```math
 e(G)=|A_0||B_0|+o(n^2)
 =\frac{n^2}{4}-\frac{(|A_0|-|B_0|)^2}{4}+o(n^2).
```

Thus any counterexample sequence with a fixed positive gap above one quarter in [Erdős 917(ii)](https://www.erdosproblems.com/917) must miss quadratically many edges across every cut with both sides of linear order. We do not know how to deduce the existence of an almost complete cut from density alone.

The [earlier argument](https://github.com/1337isnot1337/solved-conjectures/blob/b9062ae9a23d395e75abdb43e6ad4f248eabaf74/research/erdos-917-six-critical/PROOF.md) uses a tensor dimension count for two families of witness neighborhoods. Here one side can have an arbitrary bipartite graph after a few vertices are removed. We replace that side's neighborhood vectors with solutions of a linear system on the graph. They let us change a whole connected set of colors at once. Related positive linear propagation for comparing two colorings at one marked vertex appears in [Conrules, Propagation](https://github.com/Conrules/Erdos-917/blob/ee25d2c5050b4fcded7cbb29dd4c09c9b32d7b96/Erdos917/Propagation.lean) and [MarkedEdges](https://github.com/Conrules/Erdos-917/blob/ee25d2c5050b4fcded7cbb29dd4c09c9b32d7b96/Erdos917/MarkedEdges.lean). We use a single space fixed before the edge to delete is chosen, together with a second space to eliminate an extra color.

## The recoloring step

Let $`H`$ be an induced bipartite subgraph of $`G`$, with a fixed bipartition $`P,Q`$. Let $`c\in P`$ and $`X=N_H(c)\subseteq Q`$. Fix an exceptional set $`E`$ outside $`H`$. On $`V(H)`$ take the real vector space $`L`$ of functions satisfying

```math
\begin{aligned}
(1+\deg_H v)h(v)&=\sum_{u\in N_H(v)}h(u) && (v\notin X),\\
\sum_{u\in N_G(w)\cap P}h(u)&=
\sum_{u\in N_G(w)\cap Q}h(u)=0 && (w\in E).
\end{aligned}
```

Counting equations gives $`\dim L\ge |X|-2|E|`$. Every nonzero member is nonzero somewhere on $`X`$, by taking a vertex maximizing $`|h|`$ in the first equation.

**Claim.** Take a five-coloring of $`G-xy`$ with $`x\in X`$ and $`y`$ outside $`H\cup E`$. Suppose there are two colors $`p,q`$ such that

- $`c`$ has color $`p`$ and $`x,y`$ have a common color outside $`\{p,q\}`$,
- neither $`p`$ nor $`q`$ occurs outside $`H\cup E`$.

If $`h\in L`$ vanishes on every vertex of $`H`$ colored outside $`\{p,q\}`$ except possibly $`x`$, then $`h(x)=0`$.

To prove the claim, call $`p`$ the intended color on $`P`$ and $`q`$ the intended color on $`Q`$. Say a vertex is reversed if it has the other of these two colors. No vertex of $`X`$ is reversed because all see $`c`$. A reversed vertex cannot have a neighbor in $`H`$ with its intended color on that neighbor's side, since then the edge is monochromatic. Thus every neighbor in $`H`$ of a reversed vertex is reversed or colored outside $`\{p,q\}`$.

If $`h(x)\ne0`$, change the sign of $`h`$ if necessary so that $`h(x)>0`$. On each component of the reversed vertices all values are nonnegative. Indeed a negative minimum contradicts the first equation, since all boundary values are zero or $`h(x)`$. On every such component meeting $`N_H(x)`$ all values are strictly positive, by the same equation, first at a neighbor of $`x`$ and then along paths.

Give $`x`$ and every vertex in these latter components its intended color. This is proper within $`H`$. Every reversed neighbor of $`x`$ changes with it, and no edge joins different reversed components. The restored edge $`xy`$ is proper as well. A conflict with an outside vertex would have to use some $`w\in E`$ with color $`p`$ or $`q`$. If $`w`$ has color $`p`$, all its neighbors in $`P`$ were reversed or outside the two colors. The corresponding sum in the second equation consists of nonnegative terms and contains a strictly positive term at the changed neighbor. The case of $`q`$ uses $`Q`$ in the same way. Thus we obtain a proper five-coloring of $`G`$, a contradiction proving the claim.

## The two sides of the cut

Remove from both parts every vertex missing at least $`d`$ neighbors across the original cut. Call the removed set $`S`$ and the remaining parts $`A,B`$. We have $`|S|\le2M/d<2d`$ and $`|A|,|B|\ge8d`$. We prove the bound for $`A_0`$.

Fix a five-coloring after deleting each edge between $`A`$ and $`B`$. In such a coloring the endpoints have the same color, called $`0`$. Each endpoint sees every other color, since otherwise recoloring it would restore the edge. A color occurring more than $`d`$ times on one side is called heavy there. It is absent on the other side, since even after deletion a vertex misses at most $`d`$ vertices across. In particular $`0`$ is heavy on neither side. Each side has a heavy color. Colors heavy on neither side are called light.

If $`A`$ ever has just one heavy color, at most $`3d`$ vertices there lack that color. They cover all internal edges of $`A`$. Together with $`S\cap A_0`$ they prove the desired bound. Henceforth $`A`$ always has at least two heavy colors. If $`B`$ ever has just one heavy color, fix such a coloring and take $`K_B`$ to be the vertices in $`B`$ outside its heavy class. Then $`|K_B|\le2d`$ and $`B\setminus K_B`$ is independent. If that case never occurs, set $`K_B=\varnothing`$. Write $`W=K_B\cup S`$.

Whenever $`B`$ has one heavy color in the coloring after deleting $`xy`$, with $`x\in A`$ and $`y\in B\setminus K_B`$, some neighbor $`w`$ of $`y`$ has that heavy color. It must lie in $`W`$ by independence and absence of the color from $`A`$. All neighbors of $`w`$ in $`B\setminus K_B`$ have light colors.

There is a coloring with exactly two heavy colors in $`A`$. Otherwise every coloring has three there, one in $`B`$ and only the light color $`0`$. Fix $`x\in A`$. For every $`y\in N(x)\cap(B\setminus K_B)`$, the witness $`w`$ just found sees only $`y`$ in this last set, since $`x`$ sees no other vertex of color $`0`$ there. The witnesses must all be distinct. This is impossible since the set has size at least $`|B|-2d-d\ge5d`$ and $`|W|\le4d`$.

In one coloring with two heavy colors on $`A`$, let $`K_A`$ be the vertices there with light colors. Then $`|K_A|\le2d`$ and $`H=G[A\setminus K_A]`$ is bipartite. Take any vertex $`c`$ of $`H`$, choosing the names of its sides so that $`c\in P`$. Use the preceding space $`L`$ with $`E=K_A\cup S`$ and $`X=N_H(c)`$. Set

```math
Y=N_G(c)\cap(B\setminus K_B).
```

We have $`|Y|\ge5d`$.

## Eliminating the extra color

Form real matrices $`F`$ on $`V(H)\times Y`$ with each column in $`L`$ and each row summing to zero over $`N(w)\cap Y`$ for every $`w\in W`$. We show that such a matrix vanishing on all missing cross pairs must be zero.

Otherwise some entry $`F_{xy}\ne0`$ has $`x\in X`$, by the maximum argument. It is on an edge. Use its fixed deletion coloring.

If $`B`$ has two heavy colors, $`A`$ has two as well, say $`p,q`$, and only $`0`$ is light. Since $`c`$ sees $`y`$, it has a heavy color, which we call $`p`$. The column $`h=F_{\cdot y}`$ vanishes on all vertices in $`H`$ of color $`0`$ except $`x`$, because they miss $`y`$. The claim contradicts $`h(x)\ne0`$.

Suppose $`B`$ has one heavy color. Use the witness $`w`$ for $`y`$ found above, and put $`D=N(w)\cap Y`$. All of $`D`$ is light. Split $`D=D_0\cup D_1`$ by its light colors, where $`y\in D_0`$, and take $`D_1=\varnothing`$ if there is no second light color. Define

```math
 h=\sum_{z\in D_0} F_{\cdot z}
   =-\sum_{z\in D_1} F_{\cdot z}\in L.
```

We have $`h(x)=F_{xy}\ne0`$ from the first expression, since $`x`$ misses all other vertices of $`D_0`$. Thus $`D_1`$ is nonempty, $`A`$ has exactly two heavy colors and $`c`$, which sees all of $`D`$, has one of them. Take this color as $`p`$ and the other as $`q`$. Each vertex of $`H`$ other than $`x`$ with a light color misses every vertex of $`D`$ of that color. Using the corresponding expression for $`h`$ shows that $`h`$ vanishes there. Again the claim gives a contradiction.

Finally, before the missing-pair constraints the matrix space has dimension at least $`\dim L\,(|Y|-|W|)`$. Indeed, express every column in a basis of $`L`$. Each coefficient row independently satisfies at most $`|W|`$ linear conditions. The missing pairs impose at most $`M`$ more conditions. Thus

```math
 (|X|-2|E|)(|Y|-|W|)\le M<d^2.
```

Since $`|Y|-|W|\ge d`$ and $`|E|\le4d`$, we get $`\deg_H(c)=|X|<9d`$. Summing over $`c`$ and adding edges incident to $`K_A\cup(S\cap A_0)`$ gives at most $`(9/2+4)d|A_0|`$ edges. Interchanging the sides proves the other bound.
