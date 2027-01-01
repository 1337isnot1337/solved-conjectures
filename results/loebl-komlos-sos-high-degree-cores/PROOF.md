# Loebl–Komlós–Sós conjecture: high-degree cores and leaf absorption

**Status.** Restricted results for all tree sizes. The unrestricted median-degree conjecture remains open. The original written self-audit predates a [partial Lean formalization](FORMALIZATION.md) of leaf absorption and the deletion inequality. The density results remain outside Lean. No independent mathematical review or priority claim.

Let $`G`$ be a nonempty finite simple graph and $`T`$ a tree with $`k\ge 1`$ edges. Set $`H=\{x:d_G(x)\ge k\}`$, $`L=V(G)\setminus H`$, and write $`h=|H|`$, $`l=|L|`$. Non-induced embeddings are meant throughout.

## 1. Multiple rounds of leaf absorption

For a chosen leaf-pruning sequence, let $`T_0=T`$ and let $`T_{i+1}`$ result from deleting some leaves of $`T_i`$, leaving a nonempty connected tree. Let $`t_i=|V(T_i)|`$. If $`T_i`$ has two vertices, delete at most one. Define
```math
U_0=V(G),\qquad U_{i+1}=\{v\in U_i:d_{G[U_i]}(v)\ge t_i-1\}.
```
In particular $`U_1=H`$. If $`T_r`$ embeds in $`G[U_r]`$ at any stage $`r`$, then $`T`$ embeds in $`G`$. Thus, for $`t_r\ge 2`$, it is enough that a nonempty induced subgraph of $`G[U_r]`$ has average degree greater than $`t_r-2`$. If $`t_r=1`$, only $`U_r\ne\varnothing`$ is required.

**Proof.** Suppose $`T_{i+1}`$ is embedded in $`U_{i+1}`$. Each deleted leaf has a retained parent, except that when deleting one end from a single edge its parent is simply the retained vertex. Before placing the next leaf, at most $`t_i-2`$ vertices other than its parent are used in $`U_i`$: at most $`t_i-1`$ vertices total are used and the parent itself is not its neighbor. The parent has at least $`t_i-1`$ neighbors there, so an unused neighbor exists. Place all the leaves and continue backward. The density version is the Erdős–Sós theorem for the surviving tree, not for $`T`$.

For a fixed number of rounds it suffices to test maximal leaf deletion. Fix one surviving end if a two-vertex tree is reached, and keep a singleton thereafter. Until this last tie, whenever a vertex has degree at least two in the tree from maximal deletion, it has degree at least two in any larger partial-pruning tree containing it. Inductively the maximal-pruning tree is contained in the partial-pruning tree and hence has no more vertices. After a singleton is reached the cardinality inequality is automatic, irrespective of containment. The smaller cardinalities then give larger reservoirs $`U_i`$ inductively, by comparing the degree thresholds on the nested sets.

### Two-round example beyond the one-round density test

For every $`r\ge5`$, take $`T`$ to be the star with $`r`$ arms, each subdivided once; $`k=2r`$. Form a vertex set $`H`$ from disjoint wheels with $`r`$ rim vertices each, with total size $`h\ge 2r-3`$. Take an independent set $`L`$ of size $`h`$. Connect the two sets first by a $`(2r-3)`$-regular bipartite graph, using cyclic offsets on two sets of size $`h`$. Delete exactly $`r-3`$ cross edges incident to each wheel center (choices for distinct centers need not be disjoint at their low ends). Every rim vertex has total degree $`3+(2r-3)=2r`$, and every center has total degree $`r+(2r-3)-(r-3)=2r`$. All low vertices have degree at most $`2r-3`$. The median condition holds exactly.

The first pruning leaves the $`r`$-edge star. Every nonempty induced subgraph of $`G[H]`$ has average degree less than $`4`$: for a wheel subgraph with a center and $`s`$ rim vertices there are at most $`2s`$ edges and $`s+1`$ vertices; without the center the average is at most $`2`$. The one-round density test (threshold $`r-1`$) cannot certify this embedding. The second pruning leaves a singleton, and $`U_2`$ contains all the centers, so the two-round test does certify it. Also the whole graph has average degree $`2r-2r/(r+1)<2r-1`$: summing the degrees of $`H`$ and subtracting the average internal wheel degree divided by two gives this value. The example separates sufficient tests, not embeddings; the star core can also be embedded directly in a wheel.

## 2. Exact host class and counterexample constraints

If $`T`$ has $`\lambda`$ leaves and $`k\ge 2`$, then
```math
\overline d(G[H])> k-\lambda-1
```
suffices. Indeed maximal first pruning leaves a tree of order $`k+1-\lambda`$. A singleton is automatic for $`h>0`$; otherwise use the density test from Section 1. The same argument works with any nonempty induced subgraph of $`G[H]`$ in place of all of $`G[H]`$.

Under the median condition, if $`\overline d(G[H])>k-4`$, the host contains **every** $`k`$-edge tree: nonpaths have at least three leaves, and paths follow from Bazgan, Li and Woźniak. In particular, if $`e(H,L)\le 3h`$, then $`\overline d(G[H])\ge k-3`$ and the host contains every such tree. This includes every median-degree host in which the low vertices have at most three high neighbors, with no size cutoff. This class also has witnesses outside the whole-host Erdős–Sós degree guarantee: for $`k\ge 6`$ take two equal sets, put a $`(k-3)`$-regular graph on the high side, use a 3-regular cross graph, and keep the low side independent. With the two sides sufficiently large and even these graphs can be built from cyclic offsets and (if needed) an antipodal perfect matching on the high side. Then the whole-host average is $`(k+3)/2<k-1`$.

For any median-degree counterexample with target $`T`$, put $`s=\sum_{v\in H}(d_G(v)-k)\ge0`$ and $`c=e(H,L)`$. Write $`e(L)=e(G[L])`$. The two exact necessary bounds
```math
c\ge(\lambda+1)h+s,\qquad (\lambda+2)h+2s+2e(L)\le(k-1)l
```
follow as follows. The first-pruning threshold implies $`2e(G[H])\le(k-\lambda-1)h`$; the identity $`kh+s=2e(G[H])+c`$ yields the first inequality. Erdős–Sós on the whole host implies $`kh+s+c+2e(L)\le(k-1)(h+l)`$. Substitute the lower bound for $`c`$. Further, every nonempty subgraph of $`G[H]`$ has average degree at most $`k-\lambda-1`$: a subgraph above the threshold has an induced supergraph on its own vertices above the threshold. These are necessary, not sufficient conditions. In particular the two inequalities do not force a contradiction for all target shapes.

## 3. Surplus-sensitive pruning in a minimal counterexample

For fixed $`k,T`$, take a counterexample of minimum order, and then minimum number of edges. The low set is independent since deleting a low-low edge preserves all high degrees. For any nonempty $`X\subseteq L`$, write $`b(X)`$ for the number of high vertices with more than $`d_G(v)-k`$ neighbors in $`X`$. Then
```math
2b(X)>h-l+|X|.
```
Exactly $`h-b(X)`$ vertices remain high in $`G-X`$: deletion cannot raise degrees and a high vertex drops exactly when its lost neighbors exceed its surplus. If the displayed strict inequality failed, $`G-X`$ would be a smaller nonempty median-degree counterexample. In particular, every low vertex has at least $`1+\lfloor (h-l+1)/2\rfloor`$ neighbors of degree exactly $`k`$. This is a refinement of the coarse neighbor-set deletion test in the path paper below; it is not a resolution.

## Attribution and audit

- Original formulation: Erdős, Füredi, Loebl and Sós, *Discrepancy of trees*, Studia Sci. Math. Hungar. 30 (1995). See [Hladký et al., Part I, §§1 and 1.3](https://arxiv.org/abs/1408.3858), and [Part IV](https://arxiv.org/abs/1408.3870), for the exact question and the approximate theorem. Their simultaneous degree and population slack does not give the exact boundary.
- [Hladký and Piguet](https://arxiv.org/abs/0805.4834), and Cooley independently, cover the large dense regime. We make no claim to improve the dense asymptotic theorem.
- [Bazgan, Li and Woźniak](https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf), Theorem 4 and Lemma 5, supply the exact path theorem and the earlier coarse deletion argument. [Piguet and Stein](https://arxiv.org/abs/0712.3382) cover diameter at most five and specified caterpillars, a target-tree restriction.
- Use the Erdős–Sós theorem in [Wood's exposition](https://arxiv.org/abs/2609.17877), crediting the proof to GPT-6 Astra, and the earlier large-tree announcement by Ajtai, Komlós, Simonovits and Szemerédi. This resolves the distinct average-degree conjecture; it is used as an input.
- Searched the full conjecture name, spelling variants, median-degree formulations, and leaf-pruning/induced-high-set formulations. Reviewed exact versus approximate hypotheses and outside special cases. No unrestricted resolution or identical multi-round statement was verified in the sources consulted; absence of a hit does not establish novelty.
- Audit points: thresholds use edge count $`k`$ versus tree order $`k+1`$; no embedding onto low vertices is needed until a previously placed high parent has a verified reserve; the parent itself is excluded from the used-neighbor count; one-vertex cores need no density theorem; each degree sum counts internal edges twice and cross edges once. The one-round example distinguishes certificates rather than claiming host-level optimality.
