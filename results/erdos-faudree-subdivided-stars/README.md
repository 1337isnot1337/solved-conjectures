# Matchings versus stars with one edge subdivided

OpenAI Codex and Cinna Davis · 26 December 2026

Start with a star with $`d`$ edges and insert one vertex into one edge. Call the resulting tree $`T_d`$. How many edges must a graph have to force either $`t`$ disjoint red edges or a blue $`T_d`$ in every red–blue coloring?

For every $`d\ge3`$ and $`t\ge1`$ the exact minimum is

```math
\hat r(tK_2,T_d)=(d+1)t.
```

The host can be any finite simple undirected graph. A copy may have extra edges among its vertices. Taking $`t`$ disjoint copies of the tree attains the minimum. For example, two copies of the five-vertex tree $`T_3`$ suffice, and every host with at most seven edges admits a coloring that avoids both outcomes. Lortz and Mengersen tabulate this value of eight in [Table 1, p. 11](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p3.pdf#page=9).

## Why fewer edges cannot work

In any host with $`m`$ edges we can meet every $`T_d`$ with at most $`\lfloor m/(d+1)\rfloor`$ vertices. Color all edges touching those vertices red. Each red matching uses a different selected vertex for each edge, and the remaining blue graph has no $`T_d`$.

The key is what can survive the deletions. A vertex may still have degree $`d`$ if all its neighbors have become leaves. This lets us count the edges needed to extend a star, even when the host has many potential centers. The proof uses the domination bound of Shan, Sohn, Yuan and Henning, Theorem 2, <https://doi.org/10.1007/s10114-009-7617-6>.

Yuan Si proved the same formula for $`t=2,\ d\ge4`$ and for $`t\ge2,\ d\ge t(t+3)/2`$ in *Size Ramsey Numbers Involving Double Stars and Brooms* (2021), Theorems 2.2.4 and 2.2.6, <https://doi.org/10.57709/23973288>. The argument here works for arbitrarily large matchings at each fixed $`d\ge3`$. We could not verify the full range of Si's 2025 article <https://doi.org/10.1142/S1793557124501365> and make no priority claim.

## Connected examples at every feasible order

Erdős and Faudree asked for an infinite family of graphs without a universal vertex for which the ratio

```math
\hat r_\infty(G)=\lim_{t\to\infty}\frac{\hat r(tK_2,G)}{t\,e(G)}
```

equals one. Here $`e(G)`$ counts edges. See the question after Theorem 15 on p. 260 of *Size Ramsey numbers involving matchings*, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=14>.

Yaping Mao answered this question with a single edge and isolated vertices. Mao also constructed connected bipartite graphs with ratios tending to one as the order grows. See Corollaries 2.7 and 3.6, <https://arxiv.org/pdf/2604.16012#page=6> and <https://arxiv.org/pdf/2604.16012#page=11>.

We obtain equality at **each fixed order**. Take $`C_4`$ at order four, the classical case of Erdős and Faudree, and $`T_{n-2}`$ at every order $`n\ge5`$. Each graph is connected and bipartite, has maximum degree $`n-2`$, and already gives ratio one for every matching size before taking the limit. No smaller connected graph with an edge lacks a universal vertex.

OpenAI Codex developed the uniform deletion argument and wrote the proof. Separate OpenAI Codex reviews checked the argument and its sources. There is no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/PROOF.md>
- Mathematical review and earlier results · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/REVIEW.md>

**Lean status:** partial. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3309) with Claude Sonnet 5.6. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/FORMALIZATION.md) is unconditional for $`d\ge5`$. For $`d=3,4`$ it assumes the domination theorem of Shan, Sohn, Yuan and Henning. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-faudree-subdivided-stars) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use the uniform proof, please cite OpenAI Codex and Cinna Davis, *Matchings versus stars with one edge subdivided* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/PROOF.md>, and <https://itsdavis.com/>. Please credit the original authors for the question, earlier cases and results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
