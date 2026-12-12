# How many copies of each letter are needed?

[Issue #1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 11 December 2026. Research in progress.

A word represents a finite simple graph when its alphabet is the vertex set and two distinct letters alternate, after all other letters are erased, exactly when they are adjacent. The representation number $`R(G)`$ is the least positive $`k`$ for which a representing word uses each letter exactly $`k`$ times. Only graphs admitting a representation are under consideration.

**Question.** For all orders $`n\ge4`$, is $`R(G)\le\lfloor n/2\rfloor`$?

- [Cyclic color lists](slots.md) prove the sharp half-order bound for **all three-colorable graphs**, by fitting delays and advances together through three matchings.
- [A second assignment on the nonsources](covers.md) proves the half-order bound for **all cover graphs**, equivalently all triangle-free word-representable graphs. [Direct checks](check_covers.py) include shift graphs requiring more than three colors.
- [Two moves between visits](gaps.md) give a sufficient condition for omitting independent letters in general orientations, with an order dimension bound for the remaining comparisons. [Direct checks](check_gaps.py) include a family where the last-predecessor criterion fails.
- [The last predecessor of each omitted letter](last.md) proves $`\lfloor n/2\rfloor+1`$ for all three-colorable graphs, including the sharp family for the conjecture. It also gives an independent-set criterion in general orientations with [direct checks](check_last.py).
- [Pairing triangles](paired-triangles.md) gives $`\lfloor(21n+23)/38\rfloor`$ for $`n\ge3`$. It uses one triangle's middle vertex to shorten another triangle and includes [direct word checks](check_triangles.py).
- [Two ways of joining triangles](rate.md) gives $`\lfloor(41n+29)/74\rfloor`$ copies for $`n\ge3`$, decreasing the linear coefficient from $`5/9`$. The [matching construction](triangles.md) and its [direct checks](check_triangles.py) handle simultaneous shortenings.
- [Independent sets with intersecting neighborhoods](independent.md) gives $`R(G)\le |N(X)|+1+r`$ when each pair in an independent set $`X`$ has a common neighbor and the remaining vertices outside $`X\cup N(X)`$ have a tour of cost $`r`$. [Direct checks](check_independent.py) include examples with directed paths between members of $`X`$.
- [Two shortened visits](pairs.md) gives $`\lfloor(5n-1)/9\rfloor`$ copies for $`n\ge10`$. It separates the two orders needed at a common neighbor. [Direct checks](check_pairs.py) exercise both schedules.
- [Cutting chains and shortening visits](half.md) gives $`\lfloor(5n+2)/9\rfloor`$ copies at every order $`n\ge4`$. It proves the half-order conjecture for assignment cost $`q\ge\lceil n/2\rceil`$ and gives an additional width criterion. [Direct checks](check_half.py) test the shortened words.
- [Joining many cycles in two orders](blocks.md) gives $`\lfloor(5n+5)/9\rfloor`$ copies at every order $`n\ge3`$. It uses both the count construction and the assignment estimate below.
- [Grouping visits](groups.md) saves one copy for each additional member of a group passing two order tests. This includes a half-order criterion using the components of the incomparability graph. [Direct word checks](check_groups.py) exercise the construction.
- [Adding a source and a sink](insertion.md) gives a recursive way to add two vertices for one copy if the smaller count construction passes through an appropriate vector. It proves the half-order bound for orientations admitting the indicated reductions. [Checks](check_insertion.py) also test the count differences at every ordered pair.
- [Repeated insertion](repeated-insertion.md) carries only the latest source or sink through a sequence of insertions. For global sources and sinks a nonedge between successive pairs suffices for this step.
- [Scheduling disjoint visits](schedule.md) gives the minimum number of copies for a fixed orientation and prescribed disjoint visits in any order, allowing any subset of the sources to be omitted. [Direct checks](check_schedule.py) construct and test 29,334 words.
- [An antichain and its neighbors](neighborhood.md) combines the two types of visits in one word. It proves the half-order bound in additional cases when an antichain has more vertices than its neighborhood and the remaining vertices admit a covering by disjoint edges and odd cycles.
- [A construction using occurrence counts](tour.md) proves the bound for graphs with a Hamiltonian cycle, including a refinement that depends on its orientation. It also proves it for even orders with a Hamiltonian path. It gives an upper bound for every order in terms of vertex-disjoint paths.
- [Two width bounds](width.md) give a general upper bound of $`\lfloor(2n+4)/3\rfloor`$ copies. [Additional checks](check_width.py) exercise the construction for every antichain on small inputs.
- [A minimum assignment](assignment.md) sharpens the general bound to $`\lfloor(2n+1)/3\rfloor`$ for $`n\ge3`$. It allows a change of origin for individual counts and saves a round by prescribing part of a route.
- [Executable checks](check_tours.py) test the construction on finite cases. The proof is a written argument. There is no independent review or formal verification.
- The general question remains open in the sources checked. A graph can have large minimum path cover even when it admits a short representation.

## Primary statements

[Halldórsson, Kitaev and Pyatkin, Section 6, question 1](https://arxiv.org/abs/1501.07108) ask for the maximum representation number. Their Theorem 3 gives $`2(n-\omega(G))`$ for noncomplete graphs, in particular at most $`2n-4`$ when there is an edge. Their [2008 preprint, Corollary 12 and Theorem 13](https://arxiv.org/abs/0810.0310) also contains an earlier path-cover argument claiming $`n`$. The [2016 publication](https://doi.org/10.1016/j.dam.2015.07.033) uses the different general estimate above. We do not rely on the earlier path argument.

[Kitaev's survey, Section 9, p. 35](https://arxiv.org/abs/1705.05924) asks whether more than half the order, rounded down, can be necessary. [Akgün, Gent, Kitaev and Zantema, Conjecture 7](https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf) ask whether adding a universal vertex to the crown graph on $`2m`$ vertices gives the maximum at order $`2m+1`$. That graph needs $`m`$ copies for $`m\ge2`$. Thus the odd bound is sharp. It would imply the even bound by adding an isolated vertex. Indeed a representation of a noncomplete graph uses at least two copies, so appending a block of that many new letters adds an isolate. Two repetitions of a permutation work as a starting word for a complete graph. Restriction preserves the old graph.

Tiny orders are excluded explicitly. The edgeless graph on two vertices is the witness in [an earlier formal exercise](https://lefttosolve.com/p/wp-representation). The [corrected formal-conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/10174) uses $`n\ge4`$.

## Prior work and search scope

See the [source and proof audit](AUDIT.md) for the 12 December publication checks and attribution.

The same 2019 article proves the comparability-graph case by order dimension. [Colbrook and Drysdale](https://arxiv.org/abs/2609.35842) resolve Conjecture 5 about bipartite graphs. That theorem leaves Conjecture 7. [Hefty, Horn, Muir and Owens](https://doi.org/10.37236/12806) distinguish a graph's representation number from the cost of realizing a particular orientation. Their [later paper](https://doi.org/10.1016/j.jcta.2026.106215) reports lower bounds and results for variants. I checked the latter through the publisher's abstract. I also read the status and relevant arguments of [an earlier five-approach investigation](https://github.com/AlecKriebel/Math/pull/957), which explicitly leaves the general bound open.

The 11 December search covered the authors, the original statement and survey, representation number, the half-order bound, multiplicity, semi-transitive orientations, path and Hamiltonian bounds, crown graphs, and the source identifiers. It included arXiv, DataCite records including Zenodo, author pages, indexed literature, the available Semantic Scholar citations of the original papers, and OpenAlex metadata. Some citation lists were rate-limited. I checked the repository branches and open and closed issues and pull requests, the Omega tracker, Principia Math statements and solution sources, Lee Marshall's results and releases, formal-conjectures, open-math-agents, Mathlib, and personal repositories and discussions returned by the GitHub searches. The Principia match involving Kitaev was on the nullity of Riordan graphs. The project's Chen–Kitaev–Zhang entry is about records. Neither concerns this question.

I found no full resolution in that search. This is a bounded search and does not rule out unindexed or differently phrased work.
