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

Call a semicomplete completion of $`T`$ **packing-safe** when it introduces no digon and every new directed triangle contains an original quotient digon. The [substitution-closure work](SUBSTITUTION-CLOSURE.md) gives a substantial recognized class of such quotients. For every $`i`$, suppose there is a semicomplete *template* $`F_i`$ on $`n_i`$ vertices with
```math
\delta^+(F_i)\ge\delta^+(H_i),\qquad
b_{H_i}(j)\le b_{F_i}(j)\quad\text{for every }j\text{ with }b_{F_i}(j)<\infty.
```
The template need not contain any specific arc of $`H_i`$. Then $`D`$ satisfies the exact Bermond–Thomassen implication: if its minimum out-degree is at least $`2k-1`$, it has $`k`$ disjoint cycles.

Indeed, replacing the modules by the templates and completing the quotient gives a semicomplete graph with minimum out-degree at least that of $`D`$. The external out-degree in a module is the sum of the sizes of its outgoing quotient neighbors, independent of the vertex; completion only adds quotient arcs. Use the [tournament bound](https://doi.org/10.1002/jgt.21740) plus digon deletion to obtain $`k`$ short cycles in this semicomplete graph. A crossing digon projects to an original quotient digon. A triangle that visits three modules either projects to an original quotient triangle or shrinks along an original quotient digon. A triangle on two modules also shrinks to an original quotient digon, since its two directions between those modules are necessary and the completion introduced no quotient digon. Thus crossing cycles may be assigned to original quotient cycles on subsets of their former module slots. Replace internal cycles using the profile domination inequalities. This is valid despite different internal vertex identities: internal packings can be fixed first, and remaining slots may use any vertices of the same module. The exact profile rule now assembles $`k`$ cycles in $`D`$.

### Some compact template choices

Let $`d=\delta^+(H)`$. A sufficient hypothesis is that $`H`$ has a matching of at least $`\lfloor(d+1)/2\rfloor`$ digons. Use a terminal bidirected clique of size $`d+1`$; make the remaining $`n-d-1`$ vertices a transitive tournament pointing into the clique. This semicomplete template has minimum out-degree $`d`$, and its profile is exactly $`2j`$ for $`0\le j\le\lfloor(d+1)/2\rfloor`$ and infinite thereafter. All directed cycles are confined to the terminal clique.

More generally choose an integer $`r`$ with $`0\le r\le d`$ and $`s=2d-r+1\le n`$. Use a terminal block on $`s`$ vertices with $`r`$ mutually universal vertices, bidirected to the other $`m=2(d-r)+1`$ vertices, and put a cyclic regular tournament on those $`m`$ vertices. Precede the block by a transitive tournament pointing into it. This has minimum out-degree $`d`$. Its **exact** profile is
```math
b_F(j)=
\begin{cases}
3j-\min(r,j),&3j-\min(r,j)\le s,\\
\infty,&\text{otherwise}.
\end{cases}
```
Every digon uses a universal vertex, so the displayed finite value is a lower bound. A directed cyclic regular tournament of order $`m=2h+1`$ has $`\lfloor m/3\rfloor`$ disjoint triangles: for $`q=\lfloor m/3\rfloor>0`$, use triples $`(i,i+q,i+2q)`$, $`0\le i<q`$, when $`m-2q\le h`$; the steps $`q,q,m-2q`$ are forward in the cyclic tournament. This inequality holds for $`h=1`$ and $`h\ge3`$. For $`h=2`$ the triple $`(0,1,3)`$ works; # Cycle-packing profiles and virtual semicomplete modules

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

More generally choose an integer $`r`$ with $`0\le r\le d`$ and $`s=2d-r+1\le n`$. Use a terminal block on $`s`$ vertices with $`r`$ mutually universal vertices, bidirected to the other $`m=2(d-r)+1`$ vertices, and put a cyclic regular tournament on those $`m`$ vertices. Precede the block by a transitive tournament pointing into it. This has minimum out-degree $`d`$. Its **exact** profile is
```math
b_F(j)=
\begin{cases}
3j-\min(r,j),&3j-\min(r,j)\le s,\\
\infty,&\text{otherwise}.
\end{cases}
```
Every digon uses a universal vertex, so the displayed finite value is a lower bound. A directed cyclic regular tournament of order $`m=2h+1`$ has $`\lfloor m/3\rfloor`$ disjoint triangles: for $`q=\lfloor m/3\rfloor>0`$, use triples $`(i,i+q,i+2q)`$, $`0\le i<q`$, when $`m-2q\le h`$; the steps $`q,q,m-2q`$ are forward in the cyclic tournament. This inequality holds for $`h=1`$ and $`h\ge3`$. For $`h=2`$ the triple $`(0,1,3)`$ works; h=0`$ the packing is empty. Hence choose $`b=\min(r,j)`$ digons and $`c=j-b`$ triangles. If $`j\le r`$, the budget is $`2j\le s`$; one can pair $`2j`$ vertices using at least one universal vertex per pair, since $`j\le r`$. If $`j>r`$, the budget $`3j-r\le s`$ reads $`3c+r\le m`$. Take $`c`$ triangles in the regular tournament, and pair the $`r`$ universal vertices to $`r`$ distinct leftover vertices. These packs attain the bound.

As a result, a single explicit certificate on $`H`$ suffices when using this template. Let $`J=\max\{j:3j-\min(r,j)\le s\}`$. Exhibit $`J`$ disjoint cycles of length at most three, of which at least $`\min(r,J)`$ are digons. For every $`j\le J`$, choose $`\min(r,j)`$ of the digons and enough other cycles from that same pack; their total size is at most the template's exact cost. Extra digons can always stand in for triangles. This is a sufficient one-packing certificate, not claimed necessary for profile domination. The extreme $`r=d`$ gives the earlier pure-digon rule, while $`r=0`$ uses only the cyclic regular core. Exhaustive short-cycle checks agreed with the exact formula on 185 profile entries across 39 small templates.

For example, take a module on an induced directed four-cycle and one vertex bidirected to all four cycle vertices. Its minimum out-degree is two and it has a digon, so it satisfies the first template condition. But it cannot have a packing-safe completion: any semicomplete completion of the induced directed four-cycle must contain a directed triangle there, and that four-vertex induced subgraph had neither a triangle nor a digon to serve as a replacement. The virtual theorem applies to substitutions using this module (and other eligible modules), even though the earlier safe-completion class excludes such an induced subgraph. This example compares classes, not a new numerical instance of the full conjecture.

## Attribution and scope

The framework of substitutions and known results on paths and cycle factors is standard; see [Sun, *Semicomplete compositions of digraphs*](https://arxiv.org/abs/2005.01050). The tournament bound is already established, as is the extended-tournament special case (empty modules), explicitly noted by [Gutin, Li, Wang, Yeo and Zhou](https://doi.org/10.1016/j.disc.2024.114126). The recorded deductions are the exact minimal cycle-size profile rule and the profile-based virtual template transfer. A primary-source search did not verify an earlier identical theorem; priority is uncertain. The profile comparison is a hypothesis, not an efficient algorithm for testing internal cycle packing in arbitrary modules.

A supplementary audit compared the profile recurrence with exhaustive packings on 375 small substitutions, giving agreement for 1,396 packing-count entries including infeasible ones. This does not replace the written argument.


## Fractional profile and a parity specialization

Define the fractional profile $`\beta_H(\lambda)`$ to be the least $`\sum_C |C|w_C`$ over fractional cycle packings of weight $`\lambda`$ and unit vertex capacities; use infinity when infeasible. The same exact profile rule holds for the least total fractional vertex load using $`\beta`$ in place of $`b`$ and nonnegative real variables $`j_i,x_C`$. In the forward direction shortening crossing cycles only decreases their vertex loads, and the normalized weight remains $`\lambda`$. In the other direction, first realize each internal fractional profile. In module $`i`$ distribute its cross-cycle requirements $`x_C`$ among residual vertex capacities. This is possible by total supply, because every vertex in the module is eligible for every crossing occurrence there. For each quotient cycle $`C`$ with $`x_C>0`$, normalize those allocations separately inside each module to probability distributions. Lift $`C`$ by taking the product distribution of one vertex from each of its modules, with total weight $`x_C`$. The marginal at every module is its prescribed allocation, so unit vertex capacities hold. This gives the fractional objective exactly. Zero-weight quotient cycles require no distributions. This is an equivalence of profile optimizations, not an integrality assertion.

If all modules have ground profiles $`b_i(j)=2j`$ for $`0\le j\le \lfloor n_i/2\rfloor`$, the integer rule can also be written as
```math
n-2\nu(D)=\min_x\left(
\sum_C (|C|-2)x_C+\left|\left\{i:n_i-\sum_{C\ni i}x_C\ \text{is odd}\right\}\right|
\right),
```
with integer $`x_C\ge0`$ and induced module loads at most $`n_i`$. This follows by maximizing internal digons over the residual budgets. Among optima choose one with the fewest quotient-cycle copies. No chosen cycle touches a module with an odd residual budget: removing that cycle increases the internal digon count by one in each of its odd-residual modules, and hence either improves or preserves the objective while using fewer crossing cycles. Also any two selected quotient-cycle copies intersect in at most one module: removing both recovers at least one digon for each common module, giving the same contradiction. In particular no quotient cycle is repeated. More generally for every nonempty subfamily $`F`$ of the selected cycles, removing it would recover $`\sum_i\lfloor d_F(i)/2\rfloor`$ digons, where $`d_F(i)`$ is the number of its cycles meeting module $`i`$. Therefore
```math
\left|\{i:d_F(i)\ \text{is odd}\}\right|>\sum_{C\in F}(|C|-2).
```
This is an exact restriction on profiles using internal digons, even when the quotient has long cycles. Neither the fractional equivalence nor this parity restriction is a rounding theorem on arbitrary digraphs.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/0dced0286d3f9d197d8112fe6ac5fab7a671c051/research/bermond-thomassen-cycle-packing-profiles.md), blob `db2f8ad035cb6e0287f4472e276260b82b959dac`.
