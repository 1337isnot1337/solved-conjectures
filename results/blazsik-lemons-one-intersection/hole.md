# Moving one uncolored vertex in the even one-intersection problem

This note gives a necessary condition for a counterexample to [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118#page=5). The [equal-block result](README.md) concerns a different special case. Here the edge sizes and the arrangements of the edge classes are unrestricted.

## Theorem

Let $`k\ge 2`$ be even. A type is a family of edges of size at least two in which no two edges intersect in exactly one point. Take $`k`$ types on a finite vertex set, allowing overlap between families. A coloring is proper when no edge is monochromatic. Saturate each type separately by adding edges until no further subset of size at least two can be added to it while preserving the defining property.

Suppose that the resulting hypergraph has no proper vertex coloring in $`k`$ colors. **Every proper coloring of all but one vertex uses each color at least twice.** Here proper means that all edges avoiding the omitted vertex are properly colored.

Consequently, if counterexamples exist, a minimum-order counterexample has at least $`2k+1`$ vertices. For this inference, take the original color classes of the one-intersection graph as types. Saturating preserves uncolorability. Smaller induced subhypergraphs remain unions of $`k`$ types. If their one-intersection graph has chromatic number less than $`k`$, greedy coloring uses at most $`k`$ colors, by the blocker argument below. Otherwise minimality applies. Thus deleting any vertex gives a colorable hypergraph, and the bound follows. Saturation is essential to our argument for mobility. We make no assumption that a given coloring on the unsaturated edges survives saturation.

## The exchange lemma

A state is a proper coloring omitting a single vertex $`x`$, called the hole. For each vertex color $`i`$ some edge through $`x`$ has all its other vertices of color $`i`$, since insertion is impossible. Call these edges the blockers of $`i`$ at $`x`$. Blockers of distinct colors intersect exactly in $`x`$. As there are $`k`$ types, each color's blockers all belong to just one type and the types for different colors form a permutation. This also proves the greedy assertion above, since with fewer than $`k`$ types every insertion has an available color.

Fix $`i`$ and its type $`a`$. The tails of its blockers, obtained by removing $`x`$, have a common vertex. Indeed, let $`U`$ be their union. If $`U`$ has size one the assertion holds. Otherwise $`U`$ is not an edge of type $`a`$, since it is monochromatic. By saturation some edge $`f`$ of that type meets $`U`$ in a singleton $`y`$. A blocker whose tail contains $`y`$ forces $`x\in f`$, since otherwise it meets $`f`$ only in $`y`$. Now every blocker of $`i`$ contains $`y`$, since otherwise it meets $`f`$ only in $`x`$. This proves the assertion.

Fill $`x`$ with $`i`$ and omit $`y`$. This is again a state, since every newly monochromatic edge would have been a blocker. We may do this for any color, and the move is reversible. The type of the move is the same in both directions. Indeed the union of the color class and the hole has not changed, and its contained edges are exactly the blockers.

## A singleton would give a complete graph

Suppose color $`0`$ is used just at $`u`$. Keep $`0`$ fixed and consider all states reachable by the other $`r=k-1`$ colors. Let $`R`$ be the set of possible holes. For every $`v\in R`$ the pair $`uv`$ is forced as a blocker of $`0`$. Their types $`a_v`$ are pairwise distinct, so $`\lvert R\rvert\le k`$. From any one state we can exchange the hole with a vertex of each of the $`r`$ other colors. Thus $`\lvert R\rvert=k`$ and in every reachable state there is exactly one representative in $`R`$ of each nonzero color, besides the hole.

In particular any exchange of the hole with a point of $`R`$ is possible at every step. Such exchanges generate all permutations of the hole and the $`r`$ colors on $`R`$, since two colored positions can be exchanged by three hole moves. Outside $`R`$ nothing changes.

For distinct $`v,w\in R`$ and each nonzero $`j`$, let $`b_{vw}(j)`$ be the type blocking $`j`$ when $`v`$ is the hole and $`w`$ represents $`j`$. This is well defined. The set consisting of $`v,w`$ and the fixed exterior vertices of color $`j`$ determines all those blockers, independently of the other representatives. It also proves $`b_{vw}(j)=b_{wv}(j)`$.

For fixed $`v`$, form the square array with rows indexed by $`w\ne v`$ in $`R`$ and columns by $`j`$, with entries $`b_{vw}(j)`$. Every permutation transversal contains each of the $`r`$ types other than $`a_v`$ exactly once. No entry in row $`w`$ can be $`a_w`$, by symmetry.

**Array lemma.** In a square array of order $`r`$ in which every permutation transversal uses each of $`r`$ symbols once, the symbols occupy whole rows or whole columns. Indeed each symbol occurs $`r`$ times by counting transversals through a cell. Any two occurrences share a row or column, since otherwise a transversal contains both. Consequently all occurrences of a symbol lie on a single row or column, which they fill. A full row and a full column of different symbols cannot coexist.

Here a column filled with $`a_w`$ would violate the exclusion in row $`w`$. Every symbol is some $`a_w`$ with $`w\ne v`$, so the array is constant along each row. For $`r=1`$ the exclusion already contradicts the transversal condition.

Assign to the edge $`vw`$ the common value in its row, and to $`uv`$ the type $`a_v`$. Symmetry makes this a well-defined proper edge coloring of the complete graph on $`R\cup\{u\}`$ with $`k`$ types. This is impossible. Each type is a matching with at most $`k/2`$ edges, while the complete graph has $`k(k+1)/2`$ edges. This proves the theorem.

## A parity condition for larger fixed classes

Fix an arbitrary nonempty color class instead of a singleton. If the orbit using the other colors still has exactly $`k`$ possible holes, the type $`a_v`$ blocking the fixed color at each hole $`v`$ is well defined, since the fixed class never moves. Every label occurs an even number of times among these $`k`$ values. Indeed the same array proof works up to the row exclusion. If one array has constant columns, each row sees every type except $`a_v`$, forcing $`a_w=a_v`$ at every other point by that exclusion. Otherwise the row labels properly edge color the complete graph on $`R`$, missing precisely $`a_v`$ at $`v`$. Each type covers an even number of vertices by a matching, and $`k`$ is even.

## Scope

The graph in the last paragraph is auxiliary. The edges between members of $`R`$ need not be pairs of the hypergraph. Fixed exterior vertices may occur in their blockers. The proof uses the singleton class only to force the $`k`$ distinct labels $`a_v`$ and to bound the orbit size. With larger classes, blockers of different holes can share two or more vertices and have the same type. Controlling that possibility is an open step.

For odd $`k\ge3`$ the conclusion fails. Use the $`k`$ perfect matchings of a one-factorization of the complete graph on $`k+1`$ vertices as the types. Saturate each independently. Any bijection from $`k`$ colors onto the $`k`$ vertices other than the hole stays proper, and the full graph is uncolorable in $`k`$ colors.
