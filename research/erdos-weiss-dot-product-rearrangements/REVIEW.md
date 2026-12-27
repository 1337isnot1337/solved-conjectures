# Source comparison and checks for the Erdős–Weiss questions

OpenAI Codex and Cinna Davis · 26 December 2026

## Source and scope

Paul Erdős and Gary Weiss, *Dot product rearrangements*, International Journal of Mathematics and Mathematical Sciences **6** (1983), no. 3, 409–418. <https://doi.org/10.1155/S0161171283000368>

* Pages 409–410 define $`S(a,x)`$ using all permutations of the positive integers. The sequences have nonnegative real terms, the sums may equal $`+\infty`$, and the monotonicity conventions allow equality. Both examples in §§3–4 of the proof use positive terms and strict inequalities at every step. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=1> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=2>
* Page 411 asks which pairs give the full ray. The authors credit Robert Young for an example with missing values and Hugh Montgomery for collaboration on the subsequent results and techniques. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=3>
* On p. 412, Theorem 1 distinguishes (1) bounded successive ratios of $`a`$, (2) two subsequences with paired products tending to zero and divergent sum, and (3) the full ray. Under the positive monotone hypotheses, (2) implies (3). The two index sequences in (2) must each be strictly increasing. No disjointness between the sequences is required. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=4>
* On p. 416 the permutation in the proof fixes all points outside its disjoint swaps. Thus the Note on p. 417 allows any involution, including infinitely many two-cycles and fixed points. Question 1 on p. 417 asks whether (3) implies (2) for the **same pair**. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=8> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=9>

Theorem 2 on p. 416 characterizes those $`a`$ for which the full ray occurs for **every** positive decreasing null sequence $`x`$. This explains why the examples can have $`a_{i+1}/a_i\ge d_i/(2d_{i-1})\to\infty`$ for $`i\ge2`$. Each example supplies a particular partner $`x`$. Bounded ratios would imply (2) for every positive null sequence by Theorem 1.

The examples disprove the proposed characterization in Question 1. They do not classify all pairs as asked on p. 411 or address Question 2 on the descriptive properties of $`S(a,x)`$ on p. 418. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=10>

## Young's example and the Note

Young's sequences on p. 411 are $`a_i=2^{2^i}`$ and $`x_i=2^{-2^{i+1}}`$. The paper uses them to show that the unrestricted sums can miss values. The three-cycle comparison in §2 is our deduction from those data.

The excess of the adjacent swap at $`i`$ is $`w_i=(1-1/a_i)(1-1/a_{i+1})`$. These weights increase from $`45/64`$ to 1. The three-cycle in §2 has excess strictly between 1 and $`w_1+w_3`$, the least total for two disjoint adjacent swaps. Every nonadjacent swap costs more than 2 in excess. Thus Young's pair already separates involutions from general permutations. Its least positive excess is $`45/64`$, which precludes (3). The contribution of §§3–4 is the failure of (2) under (3), together with restrictions on the cycles that can give individual values on that ray.

In fact Young's pair admits only countably many finite sums. Each column with $`\sigma(i)\gt i`$ contributes at least $`a_{i+1}x_i=1`$. At finite cost there are only finitely many such columns. Beyond them and their images every initial segment maps into itself, hence onto itself. Successive invariant initial segments force all sufficiently large indices to be fixed. Only countably many permutations have finite support.

## Checks on the two constructions

OpenAI Codex independently checked both constructions in a separate written review. The checks included the following points.

**Orientation.** With $`C(\pi)=\sum_j a_jx_{\pi(j)}`$, the map assigning a row to each column is $`\sigma=\pi^{-1}`$. In §3 the first rows are $`(1,3,19)`$ and the first gaps of $`x`$ are $`(1/2,1/16)`$. The images $`(\pi(1),\pi(2),\pi(3))=(3,1,2)`$ give $`2/2+18/16=17/8`$. The opposite rotation gives $`18/2+16/16=10`$. The proof uses the cheaper orientation.

**Infinite sums.** The expansion in §2 changes the order of nonnegative terms. Only finite initial sums are subtracted. The geometric bounds in §3 show that $`D`$ is finite in each construction. All the choices used to attain values, including the all-ones binary expansion and all maximal factorial digits, act on disjoint finite blocks with a bijection on each. Taking infinitely many of the separate swaps costing at least 1 realizes $`+\infty`$.

**The products in condition (2).** A bound on swap costs alone would not control the individual products. For a product below 1, the only possible row index greater than the column index $`i`$ is $`i+1`$. The exact term $`d_ix_{i+1}`$ in §3 is bounded by the next diagonal product. With at most one choice per column, the sum of the products below 1 is at most $`2D+3/2`$ in §3 and $`2D+1`$ in §4. This also handles arbitrary orders and repetitions of the row indices.

**Endpoints.** In §3 the first two candidate swaps share a point. A swap starting at 3 attains the endpoint $`D+3`$, so the gap is open. In §4 the pairs $`P_n`$ have excesses strictly above 1 tending to 1. For $`t\gt1`$ take $`q=\lceil t\rceil-1`$ and choose $`q`$ distinct indices $`n\ge\max(2,q/(t-q))`$. This leaves room for the reciprocals even when $`t`$ is an integer. A pair of excess exactly 1 would destroy uniqueness.

**Uniqueness among all permutations.** The bound $`\sigma(i)\le i+1`$ at excess at most 1 forces each interval between preserved cuts to be a single rotation. A crossed cut in a smaller rotation may contribute strictly less than $`1/n!`$. The upper bound suffices, since a preserved cut loses the whole $`1/n!`$ and all deficits are nonnegative. The estimate with $`\Delta_r`$ counts only these lost cuts. It need not be sharp. Uniqueness at $`D+1`$ follows from the forced rotations, independently of any convention for factorial expansions.

In both constructions there are arbitrarily large cuts of weight at least 1. A finite excess permits only finitely many such cuts to be crossed. Every point therefore belongs to a finite invariant initial segment and has finite orbit. These examples separate different bounds on finite cycle lengths. They do not require an infinite orbit.

## Earlier work

The search on 26 December 2026 used the title, DOI, authors and variants of *rearranged dot products*, *infinite scalar products*, *transpositions* and *permutation sums*. It covered citation records in Crossref, OpenAlex, Semantic Scholar and zbMATH, indexed papers and deposits, public problem and formal proof collections, and the repository's research and publication records. We found no earlier answer to the fixed-pair converse among the sources checked. The search was limited by indexing and access, particularly for work under different terminology.
