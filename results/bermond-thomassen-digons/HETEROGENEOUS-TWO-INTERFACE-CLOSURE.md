# Sharp two-interface closure under heterogeneous omission budgets

**Status:** completed matching transfer for prescribed pairs in cyclic-layer models, not the unrestricted Bermond–Thomassen conjecture. Direct written self-audit; no independent review, formalization or priority claim.

Let $`A,B,C`$ be successive classes of sizes $`b,m,b`$. Fix a bijection $`\pi:A\to C`$ and allow arcs from $`A`$ to $`B`$ and from $`B`$ to $`C`$. A matched pair at $`x\in A`$ is routed by $`x\to z\to\pi(x)`$ with $`z\in B`$. Distinct routed pairs must have distinct interior vertices. Let $`r_1(x)`$ bound the omissions in the first interface out of $`x`$ and $`r_2(x)`$ the omissions in the second interface into $`\pi(x)`$. Let $`c_1(z)`$ bound first-interface omissions into $`z`$ and $`c_2(z)`$ second-interface omissions out of $`z`$. These are upper bounds, not assumed to be attained.

## Exact worst-case transfer

Call a rectangle $`X\times Y`$ with $`X\subseteq A`$ and $`Y\subseteq B`$ admissible if its pairs can be colored with two colors with the following caps: the first colors have row and column bounds $`r_1(x),c_1(z)`$, and the second colors have bounds $`r_2(x),c_2(z)`$. Rectangles with an empty side are admissible. The smallest possible maximum number of disjoint routed pairs, over all interfaces obeying the four sets of bounds, is
```math
 b+m-\max\{|X|+|Y|:X\times Y\text{ is admissible}\}.
```
The coloring feasibility for a fixed rectangle is a bipartite flow problem with lower and upper degrees. The formula is not a claimed polynomial-time algorithm for searching all rectangles.

**Proof.** Form the eligible bipartite graph on $`A,B`$, where $`xz`$ is an edge exactly if both physical arcs needed for $`x\to z\to\pi(x)`$ exist. Then maximum matching size equals the maximum number of routed pairs. By the bipartite matching–vertex-cover equality, it is $`b+m-\max(|X|+|Y|)`$ over rectangles without eligible pairs: the complement of such a rectangle is the two-side vertex cover. A rectangle without eligible pairs is admissible by tagging each pair with one interface where its arc is absent. If both are absent choose either tag; distinct pairs still correspond to distinct arcs in each interface since $`\pi`$ is a bijection. Conversely realize an admissible rectangle by deleting exactly the arcs indicated by its coloring and leaving every other arc present. This respects the omission bounds and makes the rectangle entirely ineligible. Taking a maximizing rectangle proves equality above. For feasibility of a given rectangle, let the first color be the selected edges of a bipartite graph on $`X,Y`$. Its degree at $`x`$ is between $`\max(0,|Y|-r_2(x))`$ and $`\min(|Y|,r_1(x))`$, and at $`z`$ between $`\max(0,|X|-c_2(z))`$ and $`\min(|X|,c_1(z))`$. Use source-to-row and column-to-sink arcs with these lower and upper bounds, capacity one between row and column, and the standard return arc from sink to source for a feasible integral circulation.

## Four uniform caps and an explicit sharp case

For constant caps $`r_1,r_2,c_1,c_2`$, a rectangle of positive sizes $`a,t`$ is admissible exactly when none of its degree intervals is inverted and the two allowed totals overlap:
```math
\max\{a\max(0,t-r_2),\,t\max(0,a-c_2)\}
\le
\min\{a\min(t,r_1),\,t\min(a,c_1)\}.
```
The separate noninversion requirement means $`\max(0,t-r_2)\le\min(t,r_1)`$ and $`\max(0,a-c_2)\le\min(a,c_1)`$. Necessity follows by summing the first-color degrees. For sufficiency choose an integer total in the overlap, prescribe row totals as equal as possible, and write that many first-color entries by taking consecutive columns in cyclic order across successive rows, always continuing where the previous row stopped. No row receives a repeated column since each row total is at most $`t`$. The column counts are also as equal as possible. Both balanced degree sequences belong to their respective intervals, and all remaining entries receive the second color. Thus scanning all rectangle sizes yields the exact worst case for four uniform bounds, even when the two sides and the interior width differ.

In particular let $`m=b`$ and $`r_i=c_i=e_i`$ for each interface. Then the minimum possible matched-pair count is exactly
```math
\min\{b,\,2\max(0,b-e_1-e_2)\}.
```
Put $`s=\min(b,e_1+e_2)`$. The eligible graph has at least $`b-s`$ neighbors at every vertex on both sides; each nonempty rectangle with both sides nonempty and missing all pairs has its two sizes at most $`s`$. Empty-sided rectangles contribute at most $`b`$. For sharpness choose nonnegative $`e'_i\le e_i`$ with $`e'_1+e'_2=s`$, and color an $`s`$ by $`s`$ rectangle with exactly $`e'_1`$ entries of the first color in each row and column using cyclic shifts. Color the remaining $`e'_2`$ entries per row and column with the second color. The case $`s=0`$ uses the empty rectangle. Full prescribed closure is therefore guaranteed exactly when $`e_1+e_2\le\lfloor b/2\rfloor`$.

## Cyclic layers and source scope

In a cyclic sequence of at least three layers, suppose the two consecutive interfaces under consideration run $`A\to B\to C`$, and every other layer has size $`b`$ and every other interface has a perfect matching. Fix such matchings on the remaining interfaces. Their composition from $`C`$ back to $`A`$ is a bijection; take its inverse as $`\pi`$. Each routed pair now closes one transversal directed cycle, and the cycles are pairwise vertex-disjoint. The bound can use only the two consecutive interfaces' degree information; the other matchings need not be dense. The sharpness statement concerns this prescribed closure problem, not unrestricted cycle packing with the other matchings free to change.

The two chosen interfaces need not be consecutive. Freeze perfect matchings on all other interfaces. These form two chains of fixed bijections between the chosen interfaces. The first chain identifies the vertices just after the first interface with the vertices just before the second; the return chain identifies the last class with the first. Relabel the second interface using these bijections and apply the same two-interface result. Each matched interior vertex now stands for an entire frozen path, and disjoint matched pairs use disjoint frozen paths. The two chains can have different widths provided each chain admits the stated bijections. This argument preserves all four omission profiles and does not require the other interfaces to be dense.

For regular equal-width interfaces of degree $`d`$, the displayed bound is $`\min(b,\max(0,4d-2b))`$, giving the conjectured target when $`7d\ge4b+1`$. That uniform consequence is already reported in [Schubr's December 2026 edition](https://research.luminaryoddities.org/all-research?edition=2&paper=bermond-thomassen-cayley-digraphs-disjoint-translates); it is not claimed here. The scope of this note is the exact prescribed closure under four omission profiles, the sharp two-interface bound, and the transfer with unrelated interfaces merely matched. The matching and flow ingredients are classical [Hall](https://doi.org/10.1112/jlms/s1-10.37.26) and [Ford–Fulkerson](https://doi.org/10.4153/CJM-1956-045-5). No priority is asserted. Audit checked empty-sided rectangles, the separate row and column caps, clips at zero and full width, and the matching bijection needed to close rather than permute the cycles.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/1ad61851bbf45bddd2c0cdedfc41dbf298f9bc5f/research/bermond-thomassen-heterogeneous-two-interface-closure.md), blob `3c1eb43dc4d3d761739c78ceae1ef44958c59aaa`.
