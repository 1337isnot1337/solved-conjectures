# Removing forbidden sums and mixed Sidon collisions

Let $`R`$ satisfy the [sparse-set requirements](sets.md) for $`w\ge3`$. The set may already have been thinned. Fix an admissible $`Q`$, a residue $`c`$ modulo $`Q`$ and a positive integer bound $`K`$. Write $`T=\{t\in R:t\equiv c\pmod Q\}`$.

## Lemma

We can take a cutoff $`L`$ arbitrarily large and then a larger cutoff $`J`$ with the following property. We allow any of these data chosen **after** both cutoffs.

* A finite set $`D`$ of at most $`K`$ nonnegative integers, disjoint from $`R`$, such that $`D\cup(R\cap[1,J])`$ is Sidon.
* A list of at most $`K`$ pairs $`(j,t)`$ with $`1\le j\le w`$ and $`t\gt wJ`$. The pair forbids a sum of $`j`$ terms of $`T`$ equal to $`t`$, allowing repetitions. Let $`H`$ be the set of values $`t`$ listed with $`j=w`$.

Then there is $`R^*\subset R`$ containing $`R\cap[1,L]`$, satisfying all the sparse-set requirements with the same $`\alpha,\mathcal P`$, such that

1. $`D\cup R^*`$ is Sidon and the listed sums are absent from $`T^*=T\cap R^*`$ at their stated lengths.
2. Every $`z\ge L/2`$ with $`z\equiv wc\pmod Q`$ and $`z\notin H`$ is a sum of $`w`$ distinct entries of $`T^*`$.

The uniform threshold in 2 is essential. The asymptotic statements for other residue lists may have thresholds depending on $`D`$ and the forbidden sums.

## Edges of bounded degree

Use the integers of $`R`$ as vertices. For each representation of a forbidden sum put an edge on its distinct entries. For every nontrivial pair collision in $`D\cup R`$ put an edge on the distinct entries from $`R`$ used in it. Such a collision uses both sets, since each alone is Sidon. It has no term common to its two sides. Every edge has at most $`w`$ vertices and contains a vertex above $`J`$ by the hypotheses.

We use degree to mean the number of incident edges. The degree is at most a constant $`\Delta`$ independent of the two cutoffs and the later data. For a sum edge, fixing a vertex leaves at most $`w-1`$ summands, so the short-sums property applies. For a collision edge, fix one entry in $`D`$ and the given vertex in $`R`$. If both remaining entries come from $`R`$, their sum or their difference is specified. In the difference case the difference is nonzero since the fixed entries belong to disjoint sets. Sidon uniqueness gives a bounded count. If at least one more entry belongs to $`D`$, fix it too and the last entry is determined. These counts allow repeated entries and depend only on $`K,w`$ and the short-sums bound.

Protect all vertices up to $`L`$ by erasing them **from the edges**. Each reduced edge remains nonempty. At most $`C_L`$ edges have been shortened, where $`C_L`$ depends only on $`L,\Delta`$, by the degree bound. They still contain a vertex above $`J`$.

## Choosing representations that contain no edge

An original edge inside a tuple of $`w`$ distinct vertices entails one of a bounded list of equations

```math
a_1x_1+\cdots+a_wx_w=u.
```

For a sum edge, distribute the $`j`$ slots among tuple positions, allowing repetitions. For a collision, fix the entries from $`D`$ and distribute the remaining slots with signs, omitting trivial cancellations. The number of equations is bounded in terms of $`K,w`$ alone. The coefficients have absolute value at most $`w`$. The only possible constant coefficient vectors are all ones for a listed $`w`$-term sum. Indeed a collision has at most two slots of either sign and at least one nonzero coefficient, whereas $`w\ge3`$.

Fix any admissible modulus $`m`$ and ordered residue list for a sum $`z`$ of $`w`$ terms. When $`z\notin H`$ no all-ones equation holds. For the others take a prime $`p\in\mathcal P`$ coprime to $`m`$, larger than $`2w`$ and than the bound on the number of equations. On the hyperplane $`\sum x_i=z`$ over $`\mathbb F_p`$, each of the unwanted equations holds at only $`p^{w-2}`$ points since its coefficient vector is nonconstant even modulo $`p`$. Their union misses a point. Use the coordinates of that point to refine the specified residues modulo $`mp`$ by the Chinese remainder theorem.

For this refined list all representations avoid containing any original edge. There are finitely many possible refinements for fixed $`m,p`$, even as $`D`$ and the forbidden values change. The number of available disjoint representations divided by $`(\log z)^2`$ therefore tends to infinity uniformly over those refinements. From a disjoint family remove any representation containing a shortened edge. This costs at most $`C_L`$ representations, and none when $`z\le J`$.

## A random independent set

Independently mark each vertex above $`L`$ with probability $`1/2`$. Keep the protected vertices. Keep a vertex above $`L`$ if it is marked and belongs to no wholly marked reduced edge. The resulting $`R^*`$ contains no original edge.

For each remaining representation, the following event suffices for survival. Mark all its vertices above $`L`$ and leave unmarked every vertex outside the tuple in any reduced edge meeting these vertices. There is an outside vertex in each such edge. The event involves at most $`b=w(1+w\Delta)`$ coins and has probability at least $`2^{-b}`$. Each coin occurs in at most $`1+w\Delta`$ such events for the disjoint family, because the vertex and its neighbors meet at most that many tuples. Greedy selection gives a fraction at least $`1/(1+b(1+w\Delta))`$ of the events with pairwise disjoint coin sets. An event using no coins is automatic.

It follows that from $`s`$ remaining disjoint representations, at least $`\rho s`$ survive except with probability at most $`\exp(-\rho s)`$ for some $`\rho\gt0`$ depending only on $`w,\Delta`$. This is the Bernoulli lower-tail bound applied to the selected independent events, with $`\rho`$ decreased if necessary.

First apply this estimate for $`m=Q`$ and the list consisting entirely of $`c`$. The extra prime can be fixed before the cutoffs. Choose $`L`$ large enough that the number of available disjoint representations is at least $`2(\log z)^2`$ for every admissible $`z\ge L/2`$ and every refinement, and that

```math
\sum_{z\ge L/2}\exp\big(-\rho(\log z)^2\big)\lt1 .
```

Choose $`J\gt L`$ so large that $`(\log J)^2\gt C_L`$. For every required $`z`$ at least $`(\log z)^2`$ disjoint representations remain after removing those containing shortened edges. A union bound thus gives positive probability of property 2 in the lemma.

For every fixed admissible $`m`$ and ordered list, ignore the finite set $`H`$ and let $`z`$ grow. Removing $`C_L`$ representations still leaves a count whose ratio to $`(\log z)^2`$ tends to infinity. The failure bounds are summable. Borel–Cantelli and countable intersection show that almost surely the many-representations property persists for **all** admissible moduli and lists. Size and short-sum bounds pass to subsets. This probability-one event meets the positive-probability event just obtained and proves the lemma.

[One stage](stage.md) · [Iteration](construction.md) · [Theorem](README.md)
