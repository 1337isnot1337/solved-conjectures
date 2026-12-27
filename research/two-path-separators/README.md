# Two shortest paths do not separate every planar graph evenly

Every planar graph has three shortest paths whose removal leaves components with at most half of the vertices. Are two enough? Emilie Diot and Cyril Gavoille [asked in 2010](https://dept-info.labri.fr/~gavoille/article/DG10.pdf) for a proof or disproof, Conjecture 1 of [Diot's thesis](https://theses.fr/api/v1/document/2011BOR14425) states that two are enough when the second path may be shortest in what the first one leaves, and Julien Codsi posed the question again as [Problem 31 of the 2026 Barbados Graph Theory Workshop](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf).

**Answer.** No. One independent AI reading of the full proof found no gap. There has been no external refereeing. There is a constant $`c>0`$ such that for every large $`n`$ some planar graph on $`n`$ vertices has the following property. After removing any shortest path $`P`$ and any path $`Q`$ that is shortest in the graph, or shortest in the graph without $`P`$, a component with more than $`(\frac12+c)n`$ vertices remains. So three paths are optimal. Tracked in [issue 3303](https://github.com/1337isnot1337/solved-conjectures/issues/3303).

**Idea.** The graphs are fine triangulations of a sphere whose metric is slightly perturbed by an odd function. On the round sphere two shortest paths can halve the area only by forming a great circle. For the perturbed metric, if one half of such a circle is as short as possible, the opposite half is as long as possible, to first order. So the two halves cannot both be shortest.

**Consequence.** Graphs that are 2-path separable for all weights have bounded treewidth, and some grids are not 2-path separable. This uses the theorem of Diot and Gavoille that the class is closed under minors.

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/two-path-separators/PROOF.md)

The proof gives no explicit value of $`c`$ and no explicit graph. It uses no computation. There is no Lean verification.
