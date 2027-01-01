# Review of exact maxima for common edge decompositions of graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Section and equation numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chung-erdos-graham-ulam-decompositions/PROOF.md>.

## The original questions

F. R. K. Chung, P. Erdős and R. L. Graham, *Minimal decomposition of all graphs with equinumerous vertices and edges into mutually isomorphic subgraphs*, in *Finite and Infinite Sets*, Colloquia Mathematica Societatis János Bolyai 37 (1984), 171–179, <https://doi.org/10.1016/B978-0-444-86893-0.50015-2>. The final sentence on p. 178 asks for the exact values of $`U_2(n)`$ and $`U(n)`$, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>. The theorem gives both for sufficiently large orders. The preceding question on that page concerns a prescribed quadratic edge count.

Pages 171–172 define the order of the choices, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2>. First fix a set of graphs of the same order and size. Minimize the number of parts in one common list of isomorphism types. Then maximize over the allowed sets and edge counts. For $`U(n)`$ the set at each count consists of all graphs at that count. A solution for each pair within the set could use a different list for each pair and would not suffice.

The graphs are simple and undirected, with exactly $`n`$ vertices including isolates. The pieces partition edges. Within a piece a vertex is used if it is incident to one of those edges. Isomorphic pieces have equally many used vertices, so any isomorphism extends by pairing the unused vertices arbitrarily. Conversely, an isomorphism of spanning versions restricts to the used vertices. This explains why one can represent each part by a simple graph on the original $`n`$ labels. Different parts may use different permutations.

The theorem for $`U_k(n)`$ fixes $`k\ge3`$ before taking $`n`$ sufficiently large. Its upper bound follows by restriction. For the lower bound the three witnesses can be extended to a set of $`k`$ distinct graphs at the same count, even if one asks for distinct isomorphism types. The proof supplies the witness count $`n-1`$ without asserting it is the only maximizing count.

## Earlier results and constructions

### The star comparison

F. R. K. Chung, P. Erdős, R. L. Graham, S. M. Ulam and F. F. Yao, *Minimal decompositions of two graphs into pairwise isomorphic subgraphs*, Congressus Numerantium 23 (1979), 3–18. In this paper $`U(n)`$ denotes the **pair** maximum. For a star, p. 4 uses the term “edge-dominating number.” Section 2 of our proof gives the identity in modern vertex-cover terminology. See <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=2>. The example with $`a`$ triangles and one isolate against $`S_{3a}`$ costs $`2a`$ at order $`3a+1`$, pp. 6–7, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=4> and <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=5>. Their theorem (5) on p. 8 gives $`2n/3+o(n)`$, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=6>.

Section 2 uses the Caro–Wei independent-set bound in its random-order form. See Theorem 2.10 in Andrew Lin's notes on Yufei Zhao's *The Probabilistic Method in Combinatorics*, <https://yufeizhao.com/pm/sp19/pmnotes.pdf#page=13>. This already bounds every star comparison at $`m\le n-1`$ by $`T`$. For general pairs the 1979 argument uses large common subgraphs, stars and matchings, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=9> and <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=12>. To remove the additive error, Sections 3–4 need information about the degrees of both original graphs. They deduce it from (4) and start the final decomposition afresh.

### Three or more graphs

Chung, Erdős and Graham, *Minimal decompositions of graphs into mutually isomorphic subgraphs*, Combinatorica 1 (1981), 13–24, <https://doi.org/10.1007/BF02579173>. The authors prove $`U_k(n)=3n/4+o(n)`$ for each fixed $`k\ge3`$. Their example uses a star, triangles, and a matching beside a clique. They explicitly allow asymptotically negligible adjustments, pointing out in particular that $`S_n`$ has $`n+1`$ vertices. See pp. 14–15, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=3>. At exact order, Section 5 uses $`S_{n-1}`$, a cycle and an isolate, and the largest feasible number of components of odd edge count.

Immediately before Section 3 on p. 24 the authors ask if the error could be bounded, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=12>. For each fixed $`k\ge3`$, (1) gives $`3n/4-U_k(n)\ge(1+\sqrt{n-1})/4`$ for large $`n`$, answering this question negatively.

The 1984 paper uses star forests with degree bounds that decrease as parts are removed, pp. 173–174, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=4>. In Section 7, giving one star an extra edge in certain rounds allows a strict saving at the densities where the two-edge stars alone would give a limiting cost of $`3n/4`$.

### Decompositions into two-edge parts

A. Kotzig, *Z teorie konečných pravidelných grafov tretieho a štvrtého stupňa*, Časopis pro pěstování matematiky 82 (1957), 76–92, Theorems 3 and 4, <https://dml.cz/bitstream/handle/10338.dmlcz/117236/CasPestMat_082-1957-1_5.pdf#page=3> and <https://dml.cz/bitstream/handle/10338.dmlcz/117236/CasPestMat_082-1957-1_5.pdf#page=5>. The connected even-size case of (5) is Kotzig's decomposition into adjacent pairs. For a connected odd-size graph remove a nonbridge if there is a cycle, or a leaf edge if it is a tree. The edges left lie in one even-size component, unless none remain. This also proves (5) by summing over components. Section 5 gives a direct spanning-tree construction.

The disjoint-edge step of Section 6 also follows from Z. Skupień's criterion for decomposition into copies of $`2K_2`$, quoted as Theorem 1 by J. Ivančo, M. Meszka and Z. Skupień, *Decompositions of multigraphs into parts with two edges*, Discussiones Mathematicae Graph Theory 22 (2002), 113–121, <https://bibliotekanauki.pl/articles/743551.pdf#page=2>. For the original problem and proof references see <https://bibliotekanauki.pl/articles/743551.pdf#page=9>.

In fact the list (8) can be checked directly from these classical results. In the range of Section 6, take $`p`$ adjacent pairs from any $`n-1`$ edges, using (5)–(7). Separately, adjoin $`n-1-s`$ isolated edges on new vertices to the original graph. It now has $`2(n-1)`$ edges, maximum degree at most $`n-1`$, and at most $`3\le n-1`$ edges on any three vertices. Skupień's criterion gives $`n-1`$ pairs of disjoint edges. At most $`n-1-s`$ pairs can use added edges, leaving at least $`s`$ pairs of original disjoint edges.

Complete each of these two partial pairings of the original edges arbitrarily to $`p+s`$ pairs and $`j-s`$ singles. The first has at least $`p`$ adjacent pairs and the second at most $`p`$. Use one single position as a spare. Swaps through that position can permute all the edges, since three such swaps interchange any other two positions. Each swap changes the number of adjacent pairs by at most one. Some arrangement therefore has exactly $`p`$ adjacent pairs and $`s`$ disjoint pairs, as required. The proof in Section 6 gives an alternative without auxiliary vertices.

## The two printed estimates

The source review compared the page images in the Rényi and UC San Diego copies. The text layers lose signs, fractions and the extent of radicals in these displays.

**Pair lower bound.** The estimate on p. 178 would imply an integer lower bound of $`T+1`$ in every residue class, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8> and <https://fanchung.ucsd.edu/mypaps/fanpap/60decomposition.pdf#page=8>. An example costing $`T`$ cannot rule out a different pair costing more. It is the upper bound for arbitrary pairs in Sections 3–4 that gives the discrepancy. F. Chung's *Open problems of Paul Erdős in graph theory*, Problem 101, reproduces the strict lower bound in its discussion of ordinary graphs, <https://fanchung.ucsd.edu/wp/ep.pdf#page=26>. The higher uniformities in that problem are outside the theorem.

**Family error term.** The introduction on p. 172 announces $`U(n)=3n/4+O(1)`$, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2> and <https://fanchung.ucsd.edu/mypaps/fanpap/60decomposition.pdf#page=2>. The body of the paper and the concluding remarks give three bounds that do hold with (1).

- Page 175 uses $`U_3(n)\ge3n/4-\sqrt n-1`$, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=5>.
- Theorem 3 on p. 177 gives an upper estimate of $`3n/4+O(1)`$, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=7>.
- Page 178 places $`U(n)`$ strictly between $`3n/4-\sqrt{n-1}`$ and $`3n/4+c_6`$, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>.

Indeed (1) puts the deficit from $`3n/4`$ in the interval

```math
\left[\frac{1+\sqrt{n-1}}4,\ \frac{5+\sqrt{n-1}}4\right).
```

Its left endpoint tends to infinity. Its right endpoint is eventually smaller than either allowance on the lower side above.

R. L. Graham's *A similarity measure for graphs* (1987), pp. 118–119, illustrates the triple in Figure 7, <https://mathweb.ucsd.edu/~ronspubs/87_08_similarity_measure.pdf#page=5> and <https://mathweb.ucsd.edu/~ronspubs/87_08_similarity_measure.pdf#page=6>. The distinction between leading order and exact order can be checked in the illustration. With $`9a^2`$ edges, the graph consisting of $`K_{3a}`$ and $`3a(3a+1)/2`$ isolated edges needs $`n=9a^2+6a`$ vertices. The star and triangles restrict the parts to $`S_1,S_2`$. By (5), the isolated edges force singles, and the clique requires one extra single exactly when its size is odd. The number of parts is therefore

```math
\left\lceil\frac{9a^2+3a(3a+1)/2}{2}\right\rceil
=\frac{3n}{4}-\frac{15a}{4}+O(1).
```

Thus the example gives the leading term with an unbounded deficit at its actual order. Graham's *Reflections on a Theme of Ulam* (2018), <https://doi.org/10.1007/978-3-319-97686-0_6>, uses $`n+o(n)`$ vertices for the earlier asymptotics and returns to $`n`$ for the whole family. It repeats the bounded-error formula with a reference to the earlier work, <https://mathweb.ucsd.edu/~ronspubs/18_08_Ulam.pdf#page=3> and <https://mathweb.ucsd.edu/~ronspubs/18_08_Ulam.pdf#page=5>. A change of order by $`O(\sqrt n)`$ would be invisible in the former convention.

## Checks on the upper bounds

**The assignment of high edges in Section 3.** A single star in the second graph can cross several interval boundaries. In any one interval the full stars form a consecutive run, and only two ends can be cut. Subtracting the two prefix errors costs at most $`2L`$ in length. In the first graph an endpoint that was itself an earlier center would spoil the round count. Assigning each high edge at its first marked endpoint excludes this possibility. Each endpoint then costs at most one conflict per earlier center. The rounds for these batches are separate from the parts already formed.

**The restart in Section 4.** If the minimum exceeds $`T`$, both estimates in (4) must exceed it too. They force the degree restrictions on the original graphs. After restarting, the $`s`$ remaining edges on the first side all avoid the large center. For a new pair at most $`2+2\Delta(B)+s\lt0.39n`$ slots are unavailable for large $`n`$, whereas the case requiring insertion has more than $`0.54n`$ slots. No part receives two extra edges.

**Capacity, parity and exchange in Sections 5–6.** At $`t`$ odd components the capacity test has $`h=n-2t+2`$. Multiplying by two gives $`n-h+h(h-1)\ge2n-2`$. The allowed $`t`$ differ by two, so the admissible $`h`$ differ by four. This accounts for the floor in (7), including equality at the capacity boundary. In (8) the degree exchange requires $`s+2\le j`$, and the augmentation requires a maximum collection of pairs. A collection to which no further pair can be added may still allow one pair to be replaced by two.

**Matching sizes and star forests in Section 7.** Equalizing the sizes of edge color classes is classical. See the attribution to de Werra and McDiarmid in G. Mazzuoccolo, *On the excessive [m]-index of a tree*, Lemma 1, <https://cahiersleibniz.g-scop.grenoble-inp.fr/wp-content/uploads/2019/05/Cahier200.pdf#page=4>. The interchange argument permits a prescribed common palette even when it has empty classes. With fixed $`E`$, the class sizes after sorting depend only on the palette size. In a block with $`\beta=1`$ there are exactly $`q`$ extra edges to distribute across the $`q`$ rounds, enough for the at most $`q`$ designated centers. The copies in different graphs may use different centers. Every round still has the same type.

**Limiting edge counts in Section 8.** The floors used in choosing the number of blocks affect the normalized degree bound by $`O(1/n)`$. At integer and half-integer limits the extra edge in each round gives a saving tending to $`1/(4(2q+1))`$ as the chosen margin tends to zero. Above a half-integer the switch changes the preserved difference from $`y-qx=r+o(1)`$ to $`y-(q+1)x=-\varepsilon+o(1)`$. The argument chooses the margin after passing to a convergent subsequence and before running any blocks.

**Large edge counts in Section 9.** The complete bipartite graph has fixed, very large order. The common-neighbor average is eventually large enough, with no numerical cutoff asserted. The three costs before the final block construction add to at most $`0.0808n+1`$. At $`E=1000D`$ each of the two groups of designated vertices is used 500 times per block. Losing at least $`500\cdot8`$ incident edges permits the degree bound to decrease by 4000, while the edge count drops by exactly $`1000\cdot4000`$. This preserves the relation needed at the next block.

## Related questions and scope of the review

C. Groenland, T. Johnston, D. Korándi, A. Roberts, A. Scott and J. Tan discuss the simultaneous upper estimate for graphs in the introduction to their work on random permutations, <https://arxiv.org/pdf/2202.10789#page=2> and <https://doi.org/10.1137/22M148029X>. A separate question asks for the largest number of edges in a single graph that occurs in every input. See M. Bucić, N. Draganić and B. Sudakov, *Universal and unavoidable graphs*, <https://arxiv.org/abs/1912.04889>. A common decomposition must account for all the edges, including the remainder after each removal.

G. Zaimi asks about the dependence of the pair maximum on the prescribed edge count, <https://mathoverflow.net/questions/96576/equidecomposable-graphs-unimodality-and-asymptotics>. P. Wu and Q. Peng address unimodality, <https://doi.org/10.5281/zenodo.24737052>. The formulas here maximize over that count. They leave the full dependence on it undetermined.

Separate OpenAI Codex reviews examined the two underlying arguments and compared the original texts, including the disputed page images. The literature search covered author bibliographies, citation records, preprints, forums and selected formal and computational collections. It included searches for Ulam decompositions, graph equidecomposability, similarity and mutually isomorphic subgraphs. Citation indexes differed in coverage and some queries timed out. This is a bounded source comparison, with no claim of priority.

The proposed Lean statement represents the two eventual maxima and their consequence for each fixed $`k\ge3`$. The count $`n-1`$ is a witness in the written proof. The statement reviewed here supplied no formal proof. The later [Lean proof](FORMALIZATION.md) in [#3997](https://github.com/1337isnot1337/solved-conjectures/pull/3997) verifies the eventual maxima and the witness with $`n-1`$ edges. Small orders, higher uniformities and bipartite restrictions remain outside the scope of this result.
