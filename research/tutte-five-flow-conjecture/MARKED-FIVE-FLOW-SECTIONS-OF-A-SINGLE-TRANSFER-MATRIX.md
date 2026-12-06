# Marked five-flow sections of a single transfer matrix

For two [opposite vacancy assignments](INTERPOLATING-TWO-VACANCIES-TO-COVER-BOTH-ENDS-OF-A-FIVE-FLOW-MARK.md) on a cubic graph, put $`k`$ equal to the number of positive sign changes in their comparison, and $`T=5k+4`$. A single $`T\times T`$ matrix over a finite field records every attainable choice of changed signs and every marked load. Its encoding takes $`O(k^3)`$ bits regardless of the number of ordinary vertices. The result includes comparisons with directed cycles. For an individual target load, the exact nonvanishing test works over the fixed field of five elements and can use all boundary weights equal to one.

## A linkage minor over a field independent of the size of the graph

Cut the four marked copies and add five external ports at each changing site, as in the [routing core construction](A-QUADRATIC-ROUTING-CORE-FOR-THE-MARKED-FIVE-FLOW-COMPARISON.md). Regard every unit wire, including each external port wire, as a vertex of a new digraph. Put an arc from one wire to another whenever the first can be followed by the second at a physical junction. The inlet and outlet port vertices are disjoint. For a test select five or zero ports in each ordinary terminal group and the first $`q`$ marked port wires on each side. Parallel marked copies can be labelled this way for any feasible routing of load $`q`$. Routability is equivalent to vertex-disjoint paths linking the selected inlet set $`I`$ to the selected outlet set $`O`$. An integral transshipment decomposes into these paths and possibly cycles that can be discarded. Conversely, gluing the marked ports in the paths restores the requested subflow, including any cycle produced by gluing.

Give every transition arc its own indeterminate, and write $`Q=1-A`$ for the identity minus the weighted adjacency matrix, using the destination for the row. Its determinant has constant term one. Let $`B`$ be the submatrix of $`Q^{-1}`$ with all outlet rows and inlet columns. By Jacobi's complementary minor identity the minor $`B_{O,I}`$ has numerator, up to sign, $`\det Q_{I^c,O^c}`$ and denominator $`\det Q`$. A monomial in the numerator describes disjoint directed paths from $`I`$ onto $`O`$ together with vertex-disjoint directed cycles avoiding the paths. Every other vertex uses its diagonal entry. This follows directly by tracing the selected entries of a determinant term. Conversely a path and cycle collection fixes the entries uniquely. In particular every nonzero coefficient is $`\pm1`$, in every characteristic, and the numerator is nonzero exactly when the test is feasible.

Take the product of the full determinant and the numerators of all feasible physical tests. There are at most $`5\binom{2k}{k}`$ such tests, since equally many positive and negative terminals are selected and $`0\le q\le4`$. The product is nonzero over any field. Every factor has degree at most one in each individual transition variable. Thus every individual degree of the product is at most

```math
D=1+5\binom{2k}{k}.
```

A nonzero polynomial with each variable of degree less than the field size cannot vanish on the full grid. This follows by induction using the one-variable root bound. Choose the least power of five greater than $`D`$. A single specialization over that field preserves all feasible minors and the denominator. Infeasible tests have identically zero minors. Recording the $`T^2`$ entries needs $`O(k^3)`$ bits, since each entry needs $`O(k)`$ bits; the ordering of the ports is fixed by their group labels. This is an existence bound, with a terminating search by checking candidate matrices against integral transshipment. It asserts no polynomial running time for that search.

## The section selecting whole groups of five

Use commuting inlet and outlet labels $`x_i,y_j`$, with diagonal matrices $`D_x,D_y`$. The determinant

```math
\det(1+D_y B D_x B^{\mathsf T})
=\sum_{|I|=|O|}(\det B_{O,I})^2\prod_{i\in I}x_i\prod_{j\in O}y_j
```

follows from the principal-minor expansion and Cauchy–Binet. Identify the five labels in each ordinary group to a single variable $`X`$, different for each group on either side. Keep the eight marked labels separate and take the coefficient selecting precisely the first $`q`$ marked labels on both sides. For each ordinary group apply the operator

```math
1-\left(X\frac{\partial}{\partial X}\right)^4
```

in characteristic five. Every exponent is between zero and five. Fermat's theorem therefore retains exactly exponents zero and five. Each surviving monomial specifies every selected port uniquely, so its coefficient is the squared minor of that particular physical test. In particular, the sum of the three sections for $`q=1,2,3`$ with separate load labels detects exactly whether interpolation supplies the rooted five-flow.

There is also a fixed-field test for each load, existential over internal transition weights. Among feasible profiles for the given $`q`$, select one with the fewest ordinary groups. Choose a disjoint linkage, set its transitions to one, and give all other transitions weight zero. The surviving directed paths have no directed cycle, so $`\det Q=1`$, and $`B`$ is the partial permutation from their marked and ordinary inlets to their outlets. A nonzero minor of a partial permutation selects a subset of its paired ports. Any profile contributing to the same section must contain all required marked ports and can only use the ordinary groups in the chosen profile. A proper subprofile would discard an entire ordinary group and contradict minimality. Hence this section now consists of a single monomial of coefficient one. Setting every ordinary boundary tag to one still gives one in $`\mathbb F_5`$. Conversely, a nonzero value at any legal internal specialization implies a nonzero minor of a feasible profile. The test also covers $`q=0`$, for which the empty profile is available.

Consequently cancellations in the boundary summation cannot conceal an existing repair for every internal wiring. A comparison can still have identically zero middle sections. The [exact verifier](verify_marked_gammoid_section.py) includes a cyclic Petersen comparison with only loads zero and four, and another cubic comparison with loads one and three. There are also [families of fixed signings with no intermediate load](ATOMIC-VACANCY-COMPARISONS-CAN-CHANGE-ALL-BUT-FOUR-SIGNS.md). Proving nonvanishing for a suitable choice of signings in every smallest counterexample is the remaining existence question.
