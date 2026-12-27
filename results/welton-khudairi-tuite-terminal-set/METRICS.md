# A finite metric with no terminal set

OpenAI Codex and Cinna Davis, 27 December 2026.

**Scope.** The [graph question of Welton, Khudairi and Tuite](https://oro.open.ac.uk/98050/9/98050final.pdf#page=9) asks for a terminal set in every finite graph. Here we disprove its extension to finite metric spaces. The construction uses only distances $`2,3,4`$ between distinct points. The [graph construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/GRAPH.md) transfers the obstruction to a graph of diameter four.

For distinct points $`x,y,z`$ write $`x\!-\!z\!-\!y`$ when $`d(x,y)=d(x,z)+d(z,y)`$. A set $`S`$ is in general position if it contains no such triple. Say that $`S`$ witnesses a point $`x`$ outside it when $`x\!-\!z\!-\!y`$ for some $`z,y`$ in $`S`$. A terminal set is a general-position set witnessing every outside point. In our distance range the only possible equality has lengths $`2+2=4`$. Every symmetric assignment of these three distances to distinct pairs is a metric.

## Finite extension

We use [Siniora and Solecki, Theorem 1.12 and Definition 1.11](https://arxiv.org/pdf/1705.01888v4#page=5). Take a finite set $`A`$ with three binary relations giving a partial colouring of unordered pairs. Each pair has one colour or no colour. Call a set complete if every pair in it has a colour. There is a finite extension $`B`$, inducing $`A`$ on its original points, with these two properties.

1. Every isomorphism between induced substructures of $`A`$ extends to an automorphism of $`B`$.
2. For every complete set in $`B`$, some automorphism of $`B`$ takes the set into $`A`$.

Indeed the complete sets are precisely the Gaifman cliques for these symmetric relations. Each singleton and each pair carrying any relation is moved into $`A`$, so the extension also has no loops, asymmetric pairs or pairs with more than one colour. The two properties let us transfer a prescribed extension of one example of a complete set to every copy of that set in $`B`$.

## The small configurations

Use the distances $`2,3,4`$ as the three colours. On a complete set call the pairs of colour $`2`$ red. A complete set is admissible if it satisfies all four conditions below.

* It has at most $`17`$ points.
* It is in general position.
* The red graph is a forest.
* Every subset using only colours $`2,3`$ has size at most $`8`$.

For **every** admissible set $`S`$ we construct a complete configuration on $`S`$ and one further point $`z`$ such that

1. $`S`$ does not witness $`z`$.
2. Every general-position subset of the configuration is admissible.

If $`|S|<17`$, give all pairs from $`z`$ to $`S`$ colour $`4`$. All distances from $`z`$ into $`S`$ are equal. There is no new red edge and a subset using only $`2,3`$ that contains $`z`$ has size one.

If $`|S|=17`$, the sum of red degrees is at most $`32`$. At least nine points have red degree at most three. Two of these, say $`x,y`$, have colour $`4`$ between them by the last condition. Give $`zx,zy`$ colour $`2`$. Give $`zv`$ colour $`3`$ for every red neighbour $`v`$ of $`x`$ or $`y`$ in $`S`$. Give all other new pairs colour $`4`$.

A witness for $`z`$ would have middle point $`x`$ or $`y`$ and would end at a red neighbour of that middle point. But the last distance from $`z`$ to such a neighbour is $`3`$. Also, $`x\!-\!z\!-\!y`$, so every general-position subset has size at most $`17`$, and if it includes $`z`$ it includes at most one of $`x,y`$. In such a subset the new red degree of $`z`$ is at most one. Thus no red cycle is created. A set containing $`z`$ using only $`2,3`$ contains at most one of $`x,y`$ and at most six of their red neighbours. Its size is at most $`1+1+6=8`$, as required.

## Closing the construction

Take one example of each isomorphism type of admissible set, each with its additional point as above. Form $`A`$ by taking their disjoint union, leaving pairs between different configurations uncoloured. This is finite by the size bound. Apply the finite extension theorem to obtain $`B`$.

Every complete general-position set $`S`$ in $`B`$ is admissible. Indeed it can be moved into $`A`$, where it lies in a single configuration, with the empty set allowed as well. Once in $`A`$ it is isomorphic to the designated example of that type. Extend this isomorphism by the first property. Pulling back the additional point of the designated example along the two automorphisms gives a point in $`B`$ outside $`S`$ with all its pairs to $`S`$ coloured, which $`S`$ does not witness.

We now turn $`B`$ into a metric space. Keep every assigned distance, and put distance $`4`$ on every uncoloured pair $`uv`$. For **each** such pair add a distinct point $`p_{uv}`$ at distance $`2`$ from $`u`$ and $`v`$ and at distance $`3`$ from every other point, including all other added points.

Every added point belongs to any terminal set since it has no incident distance $`4`$ and so cannot be witnessed. Consequently a terminal set cannot contain both ends of any originally uncoloured pair, as its added point lies between them. Its intersection $`S`$ with $`B`$ must be a complete general-position set in the original colouring.

Take the point of $`B`$ outside $`S`$ obtained above. The old points of the terminal set cannot witness it. An added point cannot be the far endpoint of a witness, and if an added point is the middle then the two endpoints were an uncoloured pair. Every pair from this particular outside point to $`S`$ was coloured. This rules out the last possibility and proves the contradiction.

The construction concerns only the specified distances. Replacing a pair at distance greater than one by a path introduces vertices that may witness old points or form terminal sets of their own. A graph counterexample requires a separate argument controlling those vertices.
