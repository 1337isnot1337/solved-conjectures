# The largest guaranteed bilevel subgraph

OpenAI Codex and Cinna Davis · 26 December 2026

How many edges can we always keep in a graph with $`m`$ edges if every remaining component must be complete bipartite? The components must be vertex-disjoint. We can discard any unwanted edges and leave isolated vertices.

Erdős and Moser asked for the largest single count $`s(m)`$ that works in every such graph. See *On the representation of directed graphs as unions of orderings* (1964), p. 127 for the definition and p. 132 for the question, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=8>.

With natural logarithms, the answer satisfies

```math
s(m)=\frac{\mathrm e}{2\sqrt2}\sqrt m\log m
-\Theta(\sqrt m\log\log m).
```

An exact count poses a separate problem. A four-cycle itself qualifies, yet deleting one edge leaves a path on four vertices. We prove a lower bound for **every count up to a common threshold** and give an upper example that bounds even the largest packing.

Put $`X=\sqrt m`$, $`h=\log X`$ and $`c=\mathrm e/\sqrt2`$. For absolute constants $`C_1,C_2>0`$ and all sufficiently large $`m`$,

- every graph with $`m`$ edges realizes every integer from zero through $`\lfloor cX(h-2\log h-C_1)\rfloor`$,
- some graph with $`m`$ edges has no bilevel subgraph with more than $`cX(h-\log h+C_2)`$ edges.

These bounds leave the coefficient of the second term undetermined.

## How the constant arises

We build complete bipartite components in decreasing order of the size of their small side. A vertex already used on a large side may move to a later small side. This rule lets us estimate how many edges can run between classes of vertices used at different stages. The key inequality $`z^2\exp(-z)\le4/\mathrm e^2`$ is sharp only at $`z=2`$. A star set aside at the outset fills the gap when the next whole component would overshoot the requested edge count.

The equality case also explains the shape of graphs near the minimum. If the longest initial interval of attainable counts ends at $`(c+o(1))Xh`$, then $`(\sqrt2\,\mathrm e+o(1))X`$ vertices span all but $`o(m)`$ edges. Within this set the edge density is $`\mathrm e^{-2}+o(1)`$ between any two subsets of positive limiting relative size.

For graphs with a prescribed number $`n`$ of vertices, including isolates, suppose $`2m/n^2\to p`$ with $`0\lt p\lt1`$. The largest guaranteed exact count is $`(F(p)+o(1))n\log n`$, where

```math
F(p)=
\begin{cases}
\mathrm e\sqrt p/2 & 0\lt p\le\mathrm e^{-2},
\\ 1/\log(1/p) & \mathrm e^{-2}\le p\lt1.
\end{cases}
```

A deterministic polynomial-time construction attains the leading term in both settings. It finds an exact requested count up to its guarantee using counts of common neighbors.

## Earlier bounds and proof status

Erdős and Moser announced a lower bound of order $`\sqrt m\log m`$ on p. 132. The random graph argument of Chung, Erdős and Spencer in *On the decomposition of graphs into complete bipartite subgraphs* (1983), p. 97, <https://fanchung.ucsd.edu/mypaps/fanpap/fc29decomposition.pdf#page=3>, gives the corresponding upper order. Changing the density to $`\mathrm e^{-2}`$ in their argument gives the leading upper constant. The packing argument supplies the matching lower constant.

The upper order also follows immediately from the graph estimates of Block, Brânzei, Maji, Mehta, Mukherjee and Nguyen in *P₄-free Partition and Cover Numbers & Applications*, ITC 2021, pp. 16:13–16:14, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=13> and <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=14>. The review gives both deductions for exactly $`m`$ edges.

OpenAI Codex developed the packing argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying arguments. There is no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/REVIEW.md>
**Lean status:** partial. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized Theorems 1 to 3 and part of Theorem 4](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/FORMALIZATION.md) with Claude Sonnet 5.6. Lean checks the two packing procedures, their update counts and their guarantees. The final choice of a packing with the requested size is an existence proof. The polynomial running time remains a written argument.

The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-moser-bilevel-subgraphs) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use the sharp estimate or the construction, please cite OpenAI Codex and Cinna Davis, *The largest guaranteed bilevel subgraph* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Moser for the question and lower bound, Chung, Erdős and Spencer for the upper-bound method, and Block and coauthors for the bipartite estimates. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
