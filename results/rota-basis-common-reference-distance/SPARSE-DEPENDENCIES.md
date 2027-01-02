# Rota's basis conjecture with sparse fundamental-circuit dependencies

**Status.** Structural subclass for arbitrary matroids, not an unrestricted solution. A [Lean formalization](FORMALIZATION.md) covers the theorem. The written proof has a direct audit only, with no independent mathematical review or priority claim.

## Statement

Let $`B_1,\ldots,B_n`$ be bases of a rank-$`n`$ matroid $`M`$, and let $`B`$ be a reference basis. In each row, label the common elements by themselves and match every other element $`r_{i,x}`$ to a missing reference label $`x`$ so that $`B-x+r_{i,x}`$ is a basis. Call such a cell $`(i,x)`$ special. These matchings always exist by the fundamental circuit exchange graph and Hall's theorem; the numerical condition below refers to some choice of the matchings.

On the special cells form a directed graph: put an arc $`(i,x)\to(j,y)`$ for $`i\ne j`$, $`x\ne y`$, if $`y`$ belongs to the fundamental circuit of $`r_{i,x}`$ with respect to $`B`$. Let $`m`$ be the maximum number of special cells in one row and $`D`$ the maximum outdegree. If $`D=0`$, or if
```math
n\ge(256m+4)D,
```
then the rows can be rearranged into $`n`$ transversal bases. This does not bound the total number of special cells by $`n`$. For example the condition may hold when the per-row and per-label special counts are both of order $`\sqrt n`$, provided every fundamental circuit contains only boundedly many other labels and the constants are small enough. The directed graph itself may contain cycles.

## Acyclic columns suffice

Fix a bijection of $`B`$ with the residues modulo $`n`$. Choose a permutation $`\sigma`$ of those residues as row shifts, placing reference label $`x`$ of row $`i`$ in column $`x+\sigma(i)`$. Every row and column has the labels once. Consider a column with special label set $`Y`$. Contract $`B\setminus Y`$, so $`Y`$ is a basis of the contraction. If there is no directed cycle in the induced dependency graph of its special cells, take an ordering of the labels in which each label on which a replacement depends precedes it. In the contraction the replacement $`r_x`$ is in the closure of $`x`$ and earlier labels, by its fundamental circuit. It is not in the closure of earlier labels, because already $`r_x\notin\mathop{\mathrm{cl}}_M(B-x)`$. Inductively replacing an earlier independent prefix by its corresponding replacements preserves both its rank and its span. Thus the entire set of replacements is a basis of the contraction, and the original column is a basis.

## Avoiding the directed cycles using row shifts

A directed simple cycle of length $`k`$ in a column must use distinct rows and distinct labels. For each directed cycle $`C`$ of the dependency graph with these properties, and each output column $`a`$, let the bad event be that all its cells are placed in $`a`$. This is the canonical permutation event on $`k`$ assignments $`\sigma(i)=a-x`$; their domains and ranges are distinct. Its probability is $`1/(n)_k`$, where $`(n)_k=n(n-1)\cdots(n-k+1)`$. The decreasing sequence of factors has prefix geometric mean at least $`(n!)^{1/n}\ge n/\mathrm e`$, the latter by the integral bound for the log factorial. Thus the probability is at most $`(\mathrm e/n)^k`$.

Use the negative dependency graph of [Lu and Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) on canonical random-injection events. A supergraph formed by joining any pair of events whose assignments touch a common domain row or a common residue is still a negative dependency graph. Take the local lemma parameters $`u_k=(4/n)^k`$.

Let $`C_{k,i}`$ count eligible length-$`k`$ directed cycles containing row $`i`$ and let $`C_k`$ count all those cycles, counted once up to cyclic rotation. A cycle containing row $`i`$ can be started at its unique cell in that row. There are at most $`m`$ choices of this starting cell and $`D^{k-1}`$ choices for the next $`k-1`$ steps, regardless of whether they close correctly. Thus $`C_{k,i}\le mD^{k-1}`$, and $`kC_k=\sum_i C_{k,i}\le nmD^{k-1}`$.

For any fixed row the sum of $`u_k`$ over its incident events is at most
```math
Q=\sum_{k\ge2} nmD^{k-1}(4/n)^k
=\frac{16mD}{n-4D}\le\frac1{16}.
```
For any fixed residue the same bound holds: one length-$`k`$ cycle uses that residue in exactly $`k`$ of its translated events, because its $`k`$ labels are distinct. A particular length-$`k`$ bad event can meet other events in at most its $`k`$ rows and $`k`$ residues, so the sum of their parameters is at most $`2kQ`$. All parameters are at most $`1/2`$: in the nontrivial case $`m,D\ge1`$, the numerical hypothesis gives $`n\ge260`$. Using $`\log(1-u)\ge -2u`$ for $`u\le1/2`$, the neighboring product in the asymmetric lopsided local lemma is at least $`\exp(-4kQ)\ge\exp(-k/4)`$. Finally
```math
(4/n)^k\exp(-k/4)\ \ge\ (\mathrm e/n)^k ,
```
since $`4>\mathrm e^{5/4}`$. The lemma gives a row shift permutation with no bad event. Every column dependency graph is then acyclic, giving the desired arrangement. If $`D=0`$, every column is already acyclic with any shifts.

## Why the condition is distinct

For a concrete unbounded family, use a vector reference basis indexed by residues modulo n, and in each row i replace the entries in the cyclic window of length m starting at i by $`e_x+e_{x+1}`$ in their original positions. For $`m<n`$, the dependency chain of those replacements within any row has no cycle, so each row is a basis. Every reference label is special in exactly m rows, and each replacement has exactly one other fundamental label, giving $`D\le m`$. With $`m=\lfloor\sqrt n/17\rfloor`$, for all sufficiently large n the bound $`n\ge(256m+4)D`$ holds. The total number of special entries is $`nm=\Theta(n^{3/2})`$. Choosing the special cell at position x from row x shows a directed cycle in the global dependency graph, so global acyclicity is not being assumed.

The [universal last-row refinement](ONLINE-LAST-ROW.md) jointly places the first n−1 rows while keeping arbitrary completion by a last basis in a rank-preserving extension.

## Provenance and limits

- The cyclic shift table is a standard Latin square, and the permutation local lemma is classical; neither is a novelty claim. The points here are the column fundamental-circuit acyclicity criterion and a sufficient bound based on local directed outdegree, not on a global forest or common flag.
- [Montgomery and Sauermann](https://arxiv.org/abs/2508.05601) prove asymptotically tight packing and covering relaxations; [Ercan](https://arxiv.org/abs/2612.11136) gives exact prime characteristic and common-flag results; [Yan-cheng Lin's 13–14 December collection](https://github.com/lin522026298/rota-basis-papers) includes parallel-class, repeated-basis and sparse random completion results. Neither near-constant parallel-class excess nor repeated row bases are assumptions here. Primary-source searches for fundamental-circuit restrictions, random cyclic Latin permutations, and the Rota local lemma did not locate an identical scope in the checked sources.
- The separate [common-reference distance result](https://github.com/1337isnot1337/solved-conjectures/pull/2372) treats total distance at most $`n`$ without requiring sparse dependency. Rota's unrestricted conjecture remains open.
