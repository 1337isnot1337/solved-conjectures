# Local restrictions for two diameter-two clubs

OpenAI Codex and Cinna Davis, 27 December 2026

This is a partial result for [the question of English, Mattes, McCourt and Phillips](https://arxiv.org/pdf/2105.07038v1#page=3) on $`K_{2k}`$ with a perfect matching deleted, $`k\ge 3`$. It gives a way to find a cover around a pair with no short path in one color. It leaves [the conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/3185) open.

A club of a color is a vertex set whose induced graph in that color has diameter at most two. In a red-blue coloring we want two clubs with union the whole vertex set. Their colors may coincide and the sets may overlap. Write $`w'`$ for the unique other vertex not adjacent to $`w`$, its clone. A pair is red-critical if it has no red path of length at most two in the whole graph. Define blue-critical pairs similarly.

Assume there is no cover. We use the following known facts from [English et al., Properties 4.2, 4.3 and 4.5](https://arxiv.org/pdf/2105.07038v1#page=11) and [Gyárfás and Sárközy, §2](https://arxiv.org/pdf/2506.11696#page=3). Clones have a common neighbor of each color. Each color has a critical pair and no vertex belongs to critical pairs of both colors. For a red-critical pair $`p,q`$, write $`X=p'`$ and $`Y=q'`$. Then $`pq,XY`$ are blue, $`pY,qX`$ are red, and $`X,Y`$ have a common red neighbor.

Partition the vertices outside $`p,q,X,Y`$ twice. In the first partition use the colors to $`p,q`$, in that order. In the second use the colors to $`X,Y`$.

```math
\begin{array}{c|rrrr}
 & RB&BR&BB&RR\\ \hline
(p,q)& A&B&C&\varnothing\\
(X,Y)& V&U&K&H
\end{array}
```

Thus $`U`$ is blue to $`X`$ and red to $`Y`$. The empty entry follows from red criticality.

**Theorem.** In any counterexample, for every red-critical pair,

1. $`\varnothing\ne C\subseteq H`$.
2. $`K`$ meets at most one of $`A,B`$.
3. If $`K\cap B=\varnothing`$, then $`U\cap B\ne\varnothing`$ and $`V\cap B`$ contains two distinct vertices not joined by a red edge. In particular $`d_R(q)\ge4`$. Interchanging $`p,q`$ gives the other assertion when $`K\cap A=\varnothing`$.

The same statements hold with colors exchanged. Hence at least one endpoint of every critical pair has degree at least four in its critical color. If $`K=\varnothing`$, both do. In the latter case there must be a vertex in $`U\cap A`$ with no red neighbor in $`H\cup(V\cap A)`$ and a vertex in $`V\cap B`$ with no red neighbor in $`H\cup(U\cap B)`$.

## Two club constructions

Let $`D_X=U\cup K`$ and $`D_Y=V\cup K`$. These are the outside blue neighbors of $`X,Y`$, respectively. Both sets contain a blue neighbor of $`p`$ and a blue neighbor of $`q`$. Indeed each pair from $`\{X,Y\}\times\{p,q\}`$ is a clone pair or a red edge. Since $`p,q`$ are red-critical, none of these pairs is blue-critical. The required common blue neighbors are outside the four vertices, by inspection.

If $`C`$ is empty, the two red stars centered at $`p,q`$ cover the graph. Now suppose $`c\in C`$ is blue to $`X`$. Take the red star centered at $`Y`$ and the blue set

```math
\{p,q,X,Y,c\}\cup D_Y .
```

These cover all vertices. In blue the members of $`D_Y`$ see one another through $`Y`$, and each is adjacent to at least one of $`p,q`$, which are adjacent. They reach $`X`$ through $`Y`$ and $`c`$ through $`p`$ or $`q`$. The vertex $`Y`$ reaches $`p,q`$ through $`D_Y`$ and $`c`$ through $`X`$. The vertex $`X`$ reaches $`p,q`$ through $`c`$. Hence the blue set is a club. Exchanging $`X,Y`$ and $`p,q`$ proves assertion 1.

If $`K`$ meets both $`A,B`$, take the same two sets with $`c`$ omitted. Now $`X`$ reaches $`p,q`$ through $`K\subseteq D_Y`$. This proves assertion 2.

## An obstruction on the side disjoint from K

Assume $`K\cap B=\varnothing`$. Put $`L=U\cap B`$ and $`M=V\cap B`$. Both are nonempty because $`D_X,D_Y`$ each contain a blue neighbor of $`p`$, and no such neighbor in these sets can belong to $`C`$ by assertion 1.

Consider the red star centered at $`p`$ and the red set

```math
T=\{q,X,Y\}\cup B\cup H.
```

These cover all vertices. In $`T`$, the vertices of $`B`$ see each other through $`q`$, and those of $`H`$ see each other through $`X`$. Each member of $`B`$ is red to at least one of $`X,Y`$, so reaches every member of $`H`$ in at most two steps. Also $`X,Y`$ see each other through $`C`$, $`q`$ reaches $`Y`$ through $`L`$ and reaches $`H`$ through $`X`$, and $`X`$ reaches all of $`B`$ through $`q`$. Thus the only possible failures are from $`Y`$ to vertices in

```math
M_0=\{v\in M:N_R(v)\cap(H\cup L)=\varnothing\}.
```

In particular $`M_0`$ is nonempty.

Suppose all distinct members of $`M`$ are red-adjacent. Fix $`v\in M_0`$. The pair $`Y,v`$ cannot be red-critical. Otherwise assertion 1 applied to that pair gives a common blue neighbor $`w`$ of $`Y,v`$ red-adjacent to $`Y'=q`$. The red neighbors of $`q`$ are $`X`$ and $`B`$, and $`Xv`$ is red. Thus $`w\in M`$, contradicting the assumption on $`M`$.

Choose a common red neighbor $`a_v`$ of $`Y,v`$. It cannot be $`p`$ since $`v\in B`$. It lies outside $`H\cup L`$ by definition of $`M_0`$, so it belongs to $`U\cap A`$. Adjoin all the $`a_v`$ to $`T`$. This fixes the failures from $`Y`$, and the added vertices see each other and $`L\cup H`$ through $`Y`$. Each $`a_v`$ reaches $`q,X`$ through $`v`$ and all other members of $`M`$ through $`v`$ as well. This gives a red club, contrary to assumption. Thus $`M`$ is not a red clique, even allowing a singleton as a clique. The degree claim follows from $`d_R(q)=1+|B|`$. Interchanging $`p,q`$ completes the proof.
