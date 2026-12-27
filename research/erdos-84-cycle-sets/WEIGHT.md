# Hamilton cycles with extra edges

This consequence of the disjoint-interval argument gives the optimal exponent in [Nenadov's Lemma 4.2 and Section 6](https://arxiv.org/html/2501.09904v2#S4), throughout the range of that lemma. It uses the arrays and savings in [the square-root argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/SQUARE-ROOT.md), without the lists from the cut lemma.

**Theorem.** For large $`n`$ and integers $`p\ge(\log_2 n)^9`$ there is a family $`\mathcal F`$ of subsets of $`\{3,\ldots,n\}`$ with

```math
 \sum_{S\in\mathcal F} 2^{-|S|}\le 2^{-\Omega(\sqrt p)}
```

such that the cycle set of every Hamiltonian $`n`$-vertex graph with at least $`n+p`$ edges contains a member of $`\mathcal F`$.

**Proof.** We can assume $`p\le\binom n2-n`$, since otherwise the empty family works. Keep the Hamilton cycle and exactly $`p`$ chords. Put $`L=\lceil\log_2 n\rceil`$ and $`q=\lfloor c\sqrt p\rfloor`$ with $`c\gt0`$ an absolute small constant. In particular $`q\gg_c L^{9/2}`$. Use both certificate types of Section 1 of the square-root argument, taking $`h=n`$ and allowing up to $`q/L^{17/16}`$ links in the first type. Let $`\mathcal F`$ consist of the described sets with at least $`q`$ lengths and no length outside $`\{3,\ldots,n\}`$. There are at most

```math
 2^{O(q/L^{1/16}+\sqrt q L)}=2^{o(q)}
```

of these, so it suffices to prove containment.

Suppose the graph has no such certificate. The disjoint interval prohibition in Section 2 uses only the second type and is unchanged. Split the chords by median cuts as there. At every node the number of stored chords is at most $`C q^2`$, since the single-node proof uses $`O(\sqrt q)=o(q/L^{17/16})`$ chords. For any $`u\ge L^{13/3}`$ the number of nodes at a fixed depth storing at least $`u`$ chords is $`O(q/\sqrt u)`$ by Section 2.2. Indeed, using $`t=\lfloor\sqrt u/2\rfloor`$ savings per node, the number of chords needed in that proof is

```math
 O(\sqrt q+q/u^{1/4})
 =O(\sqrt q+q/L^{13/12})=o(q/L^{17/16}).
```

The constants in these two node bounds are absolute. Nodes below the threshold $`L^{13/3}`$ account for at most

```math
 q L^{13/3}(1+\log_2 p)=o(q^2)
```

chords because there are fewer than $`q`$ nodes per depth, $`p=O_c(q^2)`$ and $`q\gg_c L^{9/2}`$. In the last limit $`c`$ is fixed, and $`(\log q)/q`$ is decreasing for large $`q`$. For the rest, summing by dyadic ranges as in Section 2.3 of the square-root argument gives an absolute $`A`$ with

```math
 p\le o(q^2)+Aq\sqrt p .
```

This is impossible for $`c\lt1/(2A)`$ and $`n`$ sufficiently large. This proves the theorem.

For sharpness in the feasible range $`p\le\binom n2-n`$, add $`p`$ chords with both ends in a consecutive block of $`r=O(\sqrt p)`$ vertices of the Hamilton cycle, taking $`r=n`$ if necessary. There are enough choices, for example with $`r=\min(n,\lceil2\sqrt p\rceil+4)`$. A cycle lies within the block or uses the entire complementary rim path because its interior vertices have degree two. Thus there are $`O(\sqrt p)`$ lengths in all. Any covering family has weight at least $`2^{-O(\sqrt p)}`$ on account of this one graph.
