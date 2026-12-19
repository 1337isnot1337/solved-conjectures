# Chvátal's toughness conjecture: connectivity–independence receivers

The [port-slot matching construction](PORT-SLOTS.md) does not require a receiver to be a clique or to have minimum degree exceeding half its order. Here are alternate local linkage conditions and a consequence. No independent mathematical review or priority claim; the existence of such a receiver partition is not asserted for arbitrary tough graphs.

**Local paired spanning cover.** For a receiver $`H`$ of order $`m`$, connectivity $`\kappa`$ and independence number $`\alpha`$, write $`b`$ for the number of prescribed disjoint pairs of distinct ports. Each of the following sufficient conditions ensures vertex-disjoint paths with those endpoints whose vertices exhaust $`H`$:
1. $`\kappa\ge(2b-1)\alpha+1`$.
2. Let $`D=\lceil2m/\kappa\rceil+2`$. Then $`(b-1)(D+2)\le\lfloor\kappa/2\rfloor`$ and $`(b-1)D\le\kappa-\alpha-1`$.

In the first case, take shortest paths for the first $`b-1`$ pairs successively, forbidding all previously used vertices and all not-yet-used ports other than the current pair. A shortest path in the residual induced graph is induced in $`H`$, so it has at most $`2\alpha`$ vertices. Before step $`j`$, at most $`2\alpha(j-1)+2(b-j)`$ vertices are forbidden, which is less than $`\kappa`$ for every $`j\le b-1`$ under the stated inequality. The final residue has connectivity at least $`\kappa-2\alpha(b-1)\ge\alpha+1`$ and independence number at most $`\alpha`$. By the Hamilton-connected form of [Chvátal–Erdős](https://www.renyi.hu/~p_erdos/1972-02.pdf), it has a spanning path between the last two ports.

In the second case use the same construction. At each intermediate step the forbidden count is at most $`(b-1)(D+2)`$, so the residual graph has connectivity at least $`\kappa/2`$. For two vertices at distance $`d`$, each of the $`d-1`$ strict interior distance layers from the first separates it from the second. Hence $`d-1`$ times the current connectivity is at most the current vertex count, which is at most $`m`$. A shortest path therefore uses at most $`D`$ vertices. Finish with the spanning Hamilton path after deleting at most $`(b-1)D`$ vertices, as above. These local estimates are sufficient tests, not claims of optimal Hamiltonian linkage bounds.

**Structured global corollary.** Fix positive $`\gamma,\delta`$ at most one. Set $`D_*=\lceil2/\gamma\rceil+2`$ and choose an integer $`q`$ with $`q\ge(D_*+2)/\gamma`$ and $`q\ge D_*/\delta`$. Suppose a $`12q`$-tough graph is partitioned into induced receivers $`H_i`$ of orders $`m_i\ge\max\{12q,2/\delta\}`$, with
```math
\kappa(H_i)\ge\gamma m_i,\qquad \kappa(H_i)-\alpha(H_i)\ge\delta m_i.
```
There is no restriction on the cross edges or on physical port overlap. Then the graph is Hamiltonian. Indeed the slot matching theorem with $`q`$ vertices per slot gives at most $`b_i=\lfloor \lceil m_i/q\rceil/2\rfloor`$ visits. In the second local test, the receiver's $`D`$ is at most $`D_*`$, and $`b_i-1\le m_i/(2q)`$. Hence the first product in that test is at most $`\gamma m_i/2`$, and since it is integral it is at most $`\lfloor\kappa(H_i)/2\rfloor`$. The second is at most $`\delta m_i/2\le\delta m_i-1\le\kappa(H_i)-\alpha(H_i)-1`$. Apply the paired cover in every receiver and lift the Euler quotient.

This gives a connectivity–independence route to physical path covers rather than an assumption of high minimum degree relative to half the order. Dense near-clique cores are not necessary inside the theorem. The unsolved step for the general conjecture is obtaining suitable local cover structures and enough protected global capacity without assuming the partition.
