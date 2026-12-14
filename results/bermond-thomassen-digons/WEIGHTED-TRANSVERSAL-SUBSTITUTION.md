# Exact packing for substitutions with weighted cycle–transversal duality

**Status:** completed structural partial for the full Bermond–Thomassen conjecture. Direct written self-audit; no independent review, Lean formalization, or priority claim.

Let $`D=T[H_1,\ldots,H_t]`$ be a substitution with nonempty modules, and let $`n_i=|V(H_i)|`$. Define $`\nu_n(T)`$ to be the largest number of copies of simple directed quotient cycles that can be selected with each quotient vertex $`i`$ used at most $`n_i`$ times. Define $`\tau_n(T)`$ to be the least weight $`\sum_{i\in U}n_i`$ of a quotient feedback vertex set $`U`$. Copies can repeat; all weights and multiplicities are integers. Always $`\nu_n(T)\le\tau_n(T)`$.

**Theorem.** Let every $`H_i`$ belong to a hereditary class in which the Bermond–Thomassen implication holds. If, for these particular module sizes, $`\nu_n(T)=\tau_n(T)`$, then $`D`$ satisfies the implication at the unrelaxed minimum out-degree $`2k-1`$ for every $`k`$. In particular, every graph obtained recursively by substitution with strongly planar quotients satisfies the exact bound. Directed-cactus quotients work as well, including arbitrarily long directed blocks; these classes are not required to admit a short-cycle-preserving semicomplete completion.

## One pivot and its unspent degree budget

Write $`b=\nu_n(T)`$. A collection of $`b`$ quotient cycles can be lifted to $`b`$ disjoint cycles in $`D`$ by using independently chosen distinct vertices of each module for its assigned occurrences. No cycle uses two vertices of one module. Thus if $`b\ge k`$ we are finished.

Otherwise take a minimum weighted feedback set $`U`$. It is proper: some singleton is acyclic, so its complement is a feedback set, and all weights are positive. Choose a sink $`i`$ in the nonempty acyclic remainder $`T-U`$. Its exterior out-degree in $`D`$ is exactly $`g_i=\sum_{i\to j}n_j\le \tau_n(T)=b`$. Reserve the $`b`$ lifted cycles, which use $`r_i\le b`$ vertices of $`H_i`$. Originally the internal minimum out-degree of $`H_i`$ was at least $`2k-1-g_i`$, so after reservation it is at least
```math
2k-1-g_i-r_i\ \ge\ 2(k-b)-1 .
```
There is at least one vertex left because $`n_i\ge 2k-g_i\ge2k-b>b\ge r_i`$. The residual induced module belongs to the hereditary input class and supplies $`k-b`$ disjoint cycles. Adjoin the reserves. For $`b=0`$ the same argument simply takes all $`k`$ cycles in the sink module, without a decrease in the packing target.

The proof only needs $`g_i+r_i\le2b`$; equality of the weighted optima is one sufficient certificate for that inequality. More generally, for any feedback set $`U`$, any lift of $`b<k`$ quotient cycles, and a sink $`i`$ of $`T-U`$, the test $`\sum_{j\in U}n_j+r_i\le2b`$ suffices even if the optima are unequal. The pivot module alone needs to satisfy the exact implication for that residual induced subgraph.

## Quotients with the weighted equality

**Strong planarity.** [Millani, Steiner and Wiederrecht, Theorem 4.12](https://arxiv.org/abs/1903.02872) explicitly prove the weighted vertex-capacitated equality for every strongly planar digraph (one can draw incoming arcs consecutively around each vertex). Their proof is via vertex splitting and planar duality applied to Lucchesi–Younger. [Guenin and Thomas](https://arxiv.org/abs/1012.2749) record the related unit-capacity strong-planarity result and explain why unweighted packing equality should not be used as a general substitute for its weighted analogue. The weighted equality is the prior input here; the contribution is its use to certify recursive substitutions via one pivot.

**Forest cycle incidence.** If the bipartite incidence graph between the quotient vertices and its simple directed cycle vertex sets is a forest, the incidence matrix is totally unimodular. For any square submatrix, its nonzero support is still a forest and therefore has an isolated row/column or a degree-one row/column. Expand or declare determinant zero and induct. The linear program for the capacity packing, with this incidence matrix, and the dual for the weighted cover are both integral. An integral cover can be truncated to zero or one. Thus weighted equality holds. This includes oriented cacti with each cyclic block coherently directed (bidirected bridges may be treated as two-vertex cycles): each directed simple cycle belongs to a single block, and the block-cut incidence is acyclic; remaining vertices in the cycle incidence are leaves or isolated. It also handles a directed flower with an arbitrary number of petals and arbitrary module sizes.

**Recursive use.** Start with singleton leaf modules and recursively substitute certified children into a strongly planar quotient, or into a forest-incidence quotient. This family is hereditary: an induced subgraph restricts the child modules, discards empty children and restricts the quotient. Strong planarity is hereditary. For a forest cycle incidence, restricting the quotient merely removes cycles that use absent vertices and removes absent vertices from the incidence graph; it creates no new quotient cycles. Induction on the number of expression-tree nodes now applies the theorem at every node. Any pre-existing hereditary class with exact packing can likewise be used as the leaves. For example, a directed four-cycle on independent modules has the weighted equality and lies in the recursive class, but its induced directed four-cycle cannot admit a packing-safe semicomplete completion (it originally has neither a digon nor a directed triangle).

The argument is not an assertion that an arbitrary quotient has weighted equality, and does not settle the unrestricted conjecture. The structural progress is the sink-of-a-weighted-transversal transfer, which can use long cross cycles without paying their lengths at the one residual module. A bounded primary-source search found the underlying weighted min–max theorems but did not verify this same packing transfer; priority remains uncertain.

Direct supplementary checks compared exact packing and cover enumeration and the chosen pivot bound on 2,025 capacitated directed-cactus models; all passed. This is not the general proof.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/183d5fdef864b5c67f5acce9626eb81377fb5cfb/research/bermond-thomassen-weighted-transversal-substitution.md), blob `c5921ad1342585b976450aeb9cd4a478ec83bd4e`.
