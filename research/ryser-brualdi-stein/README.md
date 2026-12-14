# Near transversals through connected 2-plexes

**Partial result for [ProofAtlas 491](https://www.proofatlas.ai/open-problems/#problem-ryser-brualdi-stein-partial-transversal-conjecture)** (importance ranking v36, correction 5). [Tracking issue #2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443) records the target and bounded prior work screen. The Ryser–Brualdi–Stein question asks for $n-1$ cells of any Latin square of order $n$ in distinct rows, columns and symbols. See [Wanless, Conjecture 2](https://arxiv.org/pdf/0903.5142#page=5) and [Montgomery, Theorem 1.2](https://arxiv.org/pdf/2310.19779) for the sufficiently large order theorem. The result here has no lower size threshold but assumes a block structure.

A **2-plex** selects distinct cells twice at every row, column and symbol. Its graph has one vertex per selected cell and an edge for each shared row, column or symbol. This simple cubic graph has three edge colors, each a perfect matching. Call the plex connected when the graph is connected.

Replace each cell $v$ of a Latin square by a Latin block on the same finite vector space $V$ of size $q$, using separate fibers over the rows, columns and symbols. In block $v$ use the rule

```math
z=A_v x+B_v y+t_v,
```

where $x,y,z$ index those three fibers, respectively. The two matrices are invertible. They and the offset may vary **independently in every block**. Call the new square an affine extension. A binary extension allows every possible Latin block of order two.

## Results

1. **[Transfer](TRANSFER.md).** For $q\ge 3$, the blocks above each connected 2-plex partition into $q$ connected 2-plexes. For $q=2$, this holds if the cubic graph has a Hamiltonian cycle. The binary construction preserves Hamiltonicity. Only the selected blocks have to be affine.
2. **[Last binary extension](#last-binary-extension).** Given a connected 2-plex in order $m$, choose any one of its cells to omit. Every binary extension has exactly $`2^{m+1}`$ near-transversals using one cell in each of the other $2m-1$ selected blocks and none elsewhere. Four of them can be taken disjoint.
3. **[Towers](TRANSFER.md#preserving-a-hamiltonian-cycle).** Start with a 2-plex whose cubic graph has a Hamiltonian cycle. First take any number of extensions of size two, odd prime powers at least five, powers of two at least sixteen, or size three with blocks $z=x+y+t_v$, in any order. See the [single-cycle construction](CYCLES.md) for the prime-power extension. Next take any number of arbitrary affine extensions of sizes at least three. End with a binary extension. The resulting square has a near-transversal. With no Hamiltonian prefix a connected 2-plex suffices.

This includes any binary extension of a Cayley table of a nontrivial finite nilpotent group, and also of any nontrivial finite solvable group of odd order. Arbitrary twists need not give group tables.

For instance start from a cyclic square of prime order $p$. The two diagonals $y=x$ and $y=x+1$ form a connected 2-plex. They meet each symbol twice, including when $p=2$, and the row and column edges form one cycle. Taking all disjoint adjacent pairs of translated diagonals gives $`\lfloor p/2\rfloor`$ disjoint connected 2-plexes. More generally, start with $b$ disjoint 2-plexes satisfying the tower hypotheses and take permitted intermediate block sizes of product $Q$. The last binary extension has at least

```math
4bQ \quad\text{pairwise disjoint near-transversals},\qquad
2m\, bQ\, 2^{m+1} \quad\text{near-transversals in all},
```

where $m$ is the order immediately before that binary step. For $p=2$ as starting square this gives as many disjoint near-transversals as the final order.

For the group assertions take a chief series, starting with the trivial quotient and enlarging the quotient at each step. A minimal nontrivial normal subgroup of a finite solvable group is elementary abelian. Indeed its derived subgroup is characteristic and proper, then in the abelian subgroup the elements killed by any prime dividing its order give a nontrivial characteristic subgroup. At any extension step with such kernel, write elements as $xg_i$ with $x$ in the kernel and $g_i$ a coset representative. Multiplication gives kernel coordinate $x+g_i y g_i^{-1}+t_{ij}$ in additive notation, where the conjugation denotes a linear map and $t_{ij}$ accounts for the choice of representatives. The first nontrivial quotient is cyclic of prime order. In odd order the later factors all have size at least three. In a nilpotent group take a central series refined to prime factors, so all conjugations on the kernels are trivial and the Hamiltonian construction applies at every step.

## Last binary extension

Write each block equation as $x+y+z=t_v$ over the field of two elements. Let $D$ be the connected 2-plex, $G$ its graph, and $w$ the cell to omit. Assign a bit at each endpoint of each edge, requiring the bits at opposite ends to differ. This takes one variable per edge, including edges incident to $w$. Impose the block equation on the three endpoint bits at each vertex other than $w$.

The coefficient matrix is the vertex-edge incidence matrix of $G$ with row $w$ deleted. The only dependence before deletion is the sum of all rows, since a dependence has equal coefficients at both ends of every edge. Thus the remaining $2m-1$ equations on $3m$ variables have full row rank and exactly $`2^{m+1}`$ solutions, for every choice of twists. Each solution selects a near-transversal. Conversely each such selection fixes every edge bit because every edge has a surviving endpoint. Shifting the bits at both ends of all row, column and symbol edges by $`a,b,a+b`$ respectively gives four disjoint selections as $`(a,b)`$ varies. They cover all cells of every surviving block.

The deleted block is recoverable from the projection by its missing base row and column. Thus different deletions give disjoint *sets of solutions*. To pack cell-disjoint solutions, fix just one deletion in each of the disjoint plexes.

## Relation to previous work and scope

[Davis, Jedwab, Wanless and Wiebe, sections 4–5](https://arxiv.org/pdf/2610.35611) study full transversals over 2-plexes in group quotients by a subgroup of order two. They use a graph on the three types of coordinates and an incidence rank calculation (Proposition 5.3). Our cubic graph has the same component partition on cells. The deletion argument uses that rank principle. The main additional step here is to carry **connectivity** through arbitrary affine blocks before deletion. Existence of a 2-plex alone does not give the required connectivity. A disconnected graph may leave parity obstructions in other components.

No argument here gives arbitrary Latin squares a binary quotient. For the general case see also the [local pivot obstruction](PIVOTS.md). The odd-order full transversal question in [#357](https://github.com/1337isnot1337/solved-conjectures/issues/357) and prescribed multiplicities in [#533](https://github.com/1337isnot1337/solved-conjectures/issues/533) have different quantifiers.

Written proofs and [finite checks](check.py), self-audited only. No independent review or Lean verification. No priority claim for the component lemmas.

## Checking the arguments

Run `python3 research/ryser-brualdi-stein/check.py` from the repository root. The small controls enumerate all 448 combinations of twists on the chosen blocks and a deletion for the two cyclic examples of orders two and three. They count selections directly by testing row, column and symbol conflicts, then check the disjoint packing. Independent exact-cover searches find connected partitions over four blocks of sizes three and four. A matrix check finds 48 allowed matrices among 168 in binary dimension three, with all 168 products obtained in two factors. The pivot control reproduces a 16-step cycle on the active part of [Best, Pula and Wanless, Figure 2](https://arxiv.org/pdf/1911.05936#page=8). Its bipartite graph has just one component on six columns and four symbols. The finite checks illustrate the arguments. The [Hamiltonian strengthening](CYCLES.md) uses four explicit binary cycles of sizes 16 through 128. The checker validates these witnesses directly. No exhaustive search is needed.

## Campaign handoff, 14 December 2026

[ProofAtlas 491](https://www.proofatlas.ai/open-problems/#problem-ryser-brualdi-stein-partial-transversal-conjecture) asks for a partial transversal of size $n-1$ in **every** Latin square of order $n$. This remains open here. The connected 2-plex transfer and the exact binary counts above are partial results. The [three-loss theorem](THREE.md) classifies equality for one pivot walk, with an eleven-symbol, thirty-step witness. It does not exclude simultaneous failures of all the walks in a square.

The finite controls in [check.py](check.py) passed on homelab, including all four explicit cycle witnesses. [three.py](three.py) replayed the complete period. The changed Markdown and GitHub math comparison passed on the mathematical notes. These were author checks only, with no independent review or Lean.

The next mathematical step would be to couple walks starting from different free rows of a maximum matching, using the three-branch classification to test whether their obstructions can coexist. Arbitrary squares need not have binary quotients. [PR #2487](https://github.com/1337isnot1337/solved-conjectures/pull/2487) contains the earlier unranked block theorem, without the later single-cycle strengthening or pivot work. Its main-branch handoff still requires a fresh base, full validation, queue coordination and publication checks. See [#2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443). Worker 4 releases this target at the owner's campaign stop.
