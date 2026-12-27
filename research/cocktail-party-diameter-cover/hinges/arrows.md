# A directed graph for the two clubs

OpenAI Codex and Cinna Davis, 27 December 2026

This continues the local restrictions for [the cocktail party graph question](https://github.com/1337isnot1337/solved-conjectures/issues/3185). We use the notation and the first two assertions of the theorem in the accompanying note. As before, a club is a set of diameter at most two in the specified color, with paths inside the set.

## A necessary connectivity condition

Take any two clones $`c,z`$. Write $`S,T,I,J`$ for the vertices outside this pair whose edges to $`c,z`$, in that order, are $`RR,BB,RB,BR`$, respectively. In a counterexample all four sets are nonempty by [English et al., Property 4.2](https://arxiv.org/pdf/2105.07038v1#page=11) (an empty class also gives a cover by two stars).

On $`I\cup J`$ introduce the following arcs for each $`i\in I`$, $`j\in J`$.

* Put $`i\to j`$ if there is neither a red edge $`ij`$ nor a common red neighbor of $`i,j`$ in $`S`$.
* Put $`j\to i`$ if there is neither a blue edge $`ij`$ nor a common blue neighbor of $`i,j`$ in $`T`$.

Both arcs can occur when $`i,j`$ are clones.

**Lemma.** In a counterexample this directed graph is strongly connected for every clone pair.

*Proof.* Otherwise the vertices reachable from some vertex form a nonempty proper set $`W`$ with no outgoing arc. Assign the vertices of $`I\cup J`$ to two colors as follows.

```math
\begin{aligned}
R_*&=(I\cap W)\cup(J\setminus W),\\
B_*&=(I\setminus W)\cup(J\cap W).
\end{aligned}
```

Use $`S`$ and $`R_*`$ in the red club, and $`T`$ and $`B_*`$ in the blue club. For each member of $`I\cup J`$, include in its club whichever one of $`c,z`$ it sees in the assigned color. These rules include $`c`$ somewhere because $`W\ne\varnothing`$ and $`z`$ somewhere because $`W\ne I\cup J`$. If a color gets no mixed vertices, use both $`c,z`$ with its common neighbors.

Check red first. Members of $`S`$ are red to every included center, and the centers themselves, when both present, have a two-step path through $`S`$. Each assigned vertex sees all of $`S`$ and its own mixed class in at most two steps through its center. If both mixed classes are represented, every red-assigned cross pair has a red edge or a common red neighbor in $`S`$, since no arc leaves $`W`$. There is one further distance to check. A red-assigned vertex must reach the opposite center. If it has a red neighbor in $`S`$, that neighbor suffices. Otherwise it has red edges to every red-assigned vertex of the other class and can use any one of them. When only one class is represented there is no opposite center to reach. The blue verification uses $`T`$ and the arcs from $`J`$ to $`I`$. Thus we have two clubs covering the graph. $`\square`$

## Clones of common neighbors

Let $`p,q`$ be red-critical with clones $`X,Y`$ respectively. Recall that $`pq,XY`$ are blue, $`pY,qX`$ are red, and the outside vertices are partitioned into $`A,B,C`$ by colors $`RB,BR,BB`$ to $`p,q`$. The common blue neighbors $`C`$ of $`p,q`$ form a nonempty set of common red neighbors of $`X,Y`$. Write $`D_F`$ for the outside blue neighbors of $`F\in\{X,Y\}`$.

**Proposition.** In a counterexample the clone $`z`$ of any $`c\in C`$ belongs to $`A\cup B`$ and sees at least one of $`X,Y`$ in blue. If $`z\in A`$, there is a choice $`F\in\{X,Y\}`$ with all three properties

1. $`z\in D_F`$,
2. no vertex of $`D_F\cap B`$ sees both $`c,z`$ in blue,
3. some vertex of $`D_F`$ sees $`c`$ in blue and $`z`$ in red.

When $`z\in B`$, replace $`B`$ by $`A`$ in property 2.

*Proof.* If $`z\in C`$, use the red star centered at $`c`$ and the blue star centered at $`c`$ enlarged by $`z`$. Indeed, $`p,q`$ are in the blue star and blue to $`z`$, and every other blue neighbor of $`c`$ sees at least one of $`p,q`$ in blue since $`X,Y`$ are red to $`c`$. This gives a cover.

Interchange $`p,q`$ if necessary to have $`z\in A`$. Apply the lemma to $`c,z`$. Now $`p\in J`$, $`q\in T`$, and each of $`X,Y`$ is in $`I`$ or $`S`$. Every outneighbor of $`p`$ is one of $`X,Y`$, since every other member of $`I`$ is blue to $`p`$ or has the common blue neighbor $`q`$ with $`p`$.

There is some member of $`J`$ other than $`p`$. Otherwise the blue star at $`c`$ enlarged by $`z`$ is a club, as $`q\in T`$ gives both $`cz`$ and $`pz`$ blue paths of length two, while all of $`T`$ sees $`z`$ directly. Together with the red star at $`c`$ this would cover the graph.

Take a shortest directed path from $`p`$ to any other member of $`J`$. Its first two steps are $`p\to F\to j`$ with $`F\in\{X,Y\}\cap I`$ and $`j\in J\setminus\{p\}`$. The first arc gives properties 1 and 2 because a vertex of $`D_F\cap B\cap T`$ would be a common blue neighbor of $`p,F`$ in $`T`$. The second arc implies $`Fj`$ is blue, since $`j`$ is neither $`p`$ nor $`q`$ and so cannot be the clone of $`F`$. Thus $`j`$ gives property 3. $`\square`$
