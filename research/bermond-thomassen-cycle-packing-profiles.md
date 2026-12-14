# Cycle-packing profiles and virtual semicomplete modules

**Status:** completed scoped structural transfer for Bermond–Thomassen; the full conjecture is not done. Direct written self-audit, no independent review, Lean formalization, or priority claim.

Write $`b_H(j)`$ for the least number of vertices used by any packing of $`j`$ directed cycles in $`H`$, with $`b_H(0)=0`$ and $`b_H(j)=\infty`$ if impossible. Write $`D=T[H_1,\ldots,H_t]`$ for a digraph substitution, where every arc of $`T`$ stands for all corresponding arcs between its two modules, and write $`n_i=|H_i|`$.

**Exact profile rule.** For every integer $`k\ge0`$, the $`k`$-cycle packs in $`D`$ exist precisely when there are nonnegative integers $`j_i`$ and multiplicities $`x_C`$ indexed by the directed simple quotient cycles $`C`$ such that
```math
\sum_i j_i+\sum_C x_C=k,\qquad
b_{H_i}(j_i)+\sum_{C\ni i}x_C\le n_i\quad(1\le i\le t).
```
The minimum total size among those packs is the minimum of $`\sum_i b_{H_i}(j_i)+\sum_C |C|x_C`$ over these feasible choices. The rule is about unprescribed vertices, not packings that must meet specific vertices.

A cycle contained in a module needs no change. A crossing cycle projects to a cyclic word of visited modules. Collapse consecutive equal labels, including across the chosen end of the word. This gives a nonempty closed directed walk in $`T`$ using at least two distinct labels. A shortest nonempty closed subwalk is a directed simple quotient cycle. Choose one representative vertex from the original crossing cycle for each label in that quotient cycle (one may use the runs along that subwalk). All needed cross arcs exist by substitution, including the arc back to the first representative; the resulting cycle is supported on a subset of the original vertices. Apply this separately to all crossing cycles, preserving disjointness. A minimum-size pack cannot be improved by such a shortening, so these normalized packs suffice for the profile minimum. Conversely take minimum internal witnesses and reserve the indicated number of distinct remaining vertices in each module. For every quotient-cycle copy, take one of the reserved vertices in each visited module. The inequalities suffice because cross-arcs depend only on the modules. This proves both statements.

## A virtual module transfer at the exact degree

Call a semicomplete completion of $`T`$ **packing-safe** when it introduces no digon and every new directed triangle contains an original quotient digon. The [substitution-closure work](https://github.com/1337isnot1337/solved-conjectures/blob/e22b6a23f3ffde8c16983ecbd19ccf98fef437aa/research/bermond-thomassen-substitution-closure.md) gives a substantial recognized class of such quotients. For every $`i`$, suppose there is a semicomplete *template* $`F_i`$ on $`n_i`$ vertices with
```math
\delta^+(F_i)\ge\delta^+(H_i),\qquad
b_{H_i}(j)\le b_{F_i}(j)\quad\text{for every }j\text{ with }b_{F_i}(j)<\infty.
```
The template need not contain any specific arc of $`H_i`$. Then $`D`$ satisfies the exact Bermond–Thomassen implication: if its minimum out-degree is at least $`2k-1`$, it has $`k`$ disjoint cycles.

Indeed, replacing the modules by the templates and completing the quotient gives a semicomplete graph with minimum out-degree at least that of $`D`$. The external out-degree in a module is the sum of the sizes of its outgoing quotient neighbors, independent of the vertex; completion only adds quotient arcs. Use the [tournament bound](https://doi.org/10.1002/jgt.21740) plus digon deletion to obtain $`k`$ short cycles in this semicomplete graph. A crossing digon projects to an original quotient digon. A triangle that visits three modules either projects to an original quotient triangle or shrinks along an original quotient digon. A triangle on two modules also shrinks to an original quotient digon, since its two directions between those modules are necessary and the completion introduced no quotient digon. Thus crossing cycles may be assigned to original quotient cycles on subsets of their former module slots. Replace internal cycles using the profile domination inequalities. This is valid despite different internal vertex identities: internal packings can be fixed first, and remaining slots may use any vertices of the same module. The exact profile rule now assembles $`k`$ cycles in $`D`$.

### Some compact template choices

Let $`d=\delta^+(H)`$. A sufficient hypothesis is that $`H`$ has a matching of at least $`\lfloor(d+1)/2\rfloor`$ digons. Use a terminal bidirected clique of size $`d+1`$; make the remaining $`n-d-1`$ vertices a transitive tournament pointing into the clique. This semicomplete template has minimum out-degree $`d`$, and its profile is exactly $`2j`$ for $`0\le j\le\lfloor(d+1)/2\rfloor`$ and infinite thereafter. All directed cycles are confined to the terminal clique.

More generally choose an integer $`r`$ with $`0\le r\le d`$ and $`s=2d-r+1\le n`$. Use a terminal block on $`s`$ vertices with $`r`$ mutually universal vertices, bidirected to the others, and a regular tournament on $`2(d-r)+1`$ other vertices. Precede it by a transitive tournament pointing into that block. This has minimum out-degree $`d`$. Every digon uses a universal vertex; all cycles are in the block, so every $`j`$-pack costs at least $`3j-\min(r,j)`$ and is impossible if that number exceeds $`s`$. Thus it suffices that $`b_H(j)\le3j-\min(r,j)`$ whenever $`3j-\min(r,j)\le s`$. There is no assertion that the bound on the template cost is always attained. The parameter $`r=d`$ gives the pure digon template above; $`r=0`$ uses a terminal regular tournament.

For example, take a module on an induced directed four-cycle and one vertex bidirected to all four cycle vertices. Its minimum out-degree is two and it has a digon, so it satisfies the first template condition. But it cannot have a packing-safe completion: any semicomplete completion of the induced directed four-cycle must contain a directed triangle there, and that four-vertex induced subgraph had neither a triangle nor a digon to serve as a replacement. The virtual theorem applies to substitutions using this module (and other eligible modules), even though the earlier safe-completion class excludes such an induced subgraph. This example compares classes, not a new numerical instance of the full conjecture.

## Attribution and scope

The framework of substitutions and known results on paths and cycle factors is standard; see [Sun, *Semicomplete compositions of digraphs*](https://arxiv.org/abs/2005.01050). The tournament bound is already established, as is the extended-tournament special case (empty modules), explicitly noted by [Gutin, Li, Wang, Yeo and Zhou](https://doi.org/10.1016/j.disc.2024.114126). The recorded deductions are the exact minimal cycle-size profile rule and the profile-based virtual template transfer. A primary-source search did not verify an earlier identical theorem; priority is uncertain. The profile comparison is a hypothesis, not an efficient algorithm for testing internal cycle packing in arbitrary modules.

A supplementary audit compared the profile recurrence with exhaustive packings on 375 small substitutions, giving agreement for 1,396 packing-count entries including infeasible ones. This does not replace the written argument.
