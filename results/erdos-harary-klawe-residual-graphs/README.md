# The smallest connected residually complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Choose any vertex of a graph and delete it together with all its neighbors. Repeat in the remaining graph. How few vertices can a connected graph have if every sequence of $`m`$ moves leaves a clique of order $`n`$? Is the smallest graph unique?

Take positive integers $`m,n`$ and finite simple undirected graphs. We require that every sequence of fewer than $`m`$ moves leave a nonempty graph. The remaining graphs need not be connected.

**For $`n\gt 2m(m+1)`$, the minimum is $`(m+1)(n+m)`$ vertices.** The only graph attaining it, up to isomorphism, is

```math
K_{m+1}\square K_{n+m}.
```

Arrange the vertices in $`m+1`$ rows and $`n+m`$ columns. Join two distinct vertices whenever they share a row or a column. Each move erases a row and a column, leaving a single row of length $`n`$ after $`m`$ moves.

P. Erdős, F. Harary and M. Klawe gave this construction in Example 2 of *Residually-Complete Graphs*, Annals of Discrete Mathematics **6** (1980), 117–123, <https://doi.org/10.1016/S0167-5060(08)70698-8>. See p. 122, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. Their Conjecture 2 asks for eventual uniqueness at minimum order, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=7>. The theorem answers this for every fixed $`m`$ and identifies the minimizer.

To recover the grid from the deletion rule, we first partition any graph at or below the proposed order into large cliques. These are the rows. With only two rows left, counting missing edges shows that their surviving sizes agree. We use this fact to control the degrees into each short row. If some rows were shorter than $`n+m`$, the extra vertices forced in other rows would exceed the total number saved. Once the rows have equal size, the edges between them form perfect matchings that agree on the columns.

J. Liao, G. Long and M. Li announced the general large-$`n`$ conclusion in 2012, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. Their paper gives results for two and three moves. [Liao (2018)](https://cqnuj.cqnu.edu.cn/cqsfdxxbzrb/article/pdf/180514#page=2) also states eventual uniqueness and the minimum order. We found no proof for arbitrary $`m`$ in either article. The proof here gives an explicit sufficient range. We make no priority claim.

The least $`N`$ such that this product is the unique minimizer for all $`n\ge N`$ grows quadratically in $`m`$. The lower bound comes from earlier constructions that tie or beat the product. It leaves open how soon uniqueness alone must hold.

OpenAI Codex developed the proof and checked the sources. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-harary-klawe-residual-graphs/PROOF.md>
- Mathematical review, earlier results and cutoff bounds · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-harary-klawe-residual-graphs/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-harary-klawe-connected-residual-graphs) states the main one with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The smallest connected residually complete graphs* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-harary-klawe-residual-graphs/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős, Harary and Klawe for the question and product, and cite the original sources for any earlier results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
