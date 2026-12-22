# Four-critical minimum degree — sources and verification

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1495) · [Main proof](PROOF.md) · [Implementation](ROUTING.md)

## Which question is answered?

The [Chung–Graham Erdős catalogue](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CriticalWithLargeMinDegree.html) defines $`g(n,k)`$ to be the largest minimum degree of an edge-critical $`k`$-chromatic graph of order $`n`$. It asks “What is the magnitude of $`g(n,k)`$?” and singles out the linear lower bound at four. We determine the magnitude at four, up to absolute constant factors, for every sufficiently large order.

- [Erdős, Problems and results on chromatic numbers in finite and infinite graphs](https://www.renyi.hu/~p_erdos/1985-26.pdf#page=9), p. 209, asks the linear question. The [2015 collection edited by Markström](https://arxiv.org/pdf/1511.00270#page=11), Problem 5.1, records it via Simonovits, who describes the cube-root minimum degree construction. See also [Simonovits, On colour-critical graphs](https://www.renyi.hu/~miki/SimColourCrit.pdf#page=2) and Toft, *Two theorems on critical 4-chromatic graphs*, Studia Sci. Math. Hungar. 7 (1972), 83–89.
- [Ethan Yang's paper](https://github.com/ethn-y/erdos-1032/blob/2349e96aaf0e7e1cb1c1780e79df27e521c659b1/paper/Erdos-1032-Sparse-Coloring-Certificates.pdf), Theorem 2.1 and Corollary 2.3, supplies the quantitative upper estimate. Its [verification record](https://conjectures.io/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8) covers the negative answer to the linear question. The new lower bound has no role in that earlier proof. The algebra recovering an upper bound of order $`n/\log n`$ is given at the start of our proof.
- The [Erdős Problems entry](https://www.erdosproblems.com/1032), [forum](https://www.erdosproblems.com/forum/thread/1032), and [formal-conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1032.lean) also discuss five colors. The [November 29 proof](https://github.com/lefttosolve2/open-math-agents/pull/66159) gives a linear family for five, and Dirac’s joins of odd cycles already give a linear family for six. Neither linear-existence question is claimed here.
- The separate [Erdős problem 917](https://www.erdosproblems.com/917) maximizes **edge count**. That permits vertices of bounded degree. In the present construction every vertex, even in the finite control tables, must have many incident edges that survive any reduction to a critical subgraph.

## Checks on the construction

The two proof files are meant to be read together. Particular points that can break a construction of this kind are as follows.

1. **The controls must be forced.** The triangle-power argument shows that every normalized coloring selects one point in each table. The common subgraphs force compatibility. Each address digit has its own refinement so no table grows with the address length. Even the auxiliary function vertices have known colors for the three roles in which their copy is inactive.
2. **An address must select the same block on both sides.** In a square array the selected row and column meet once. In a control array the two trees read the same block digits. The special choice selects the control even when it occurs in several blocks. Only one right vertex takes that control's color.
3. **The return edges must also be proper.** The intermediate copy tolerates either color of an outgoing target vertex. The preceding copy can choose its output colors separately. Grouping a subdivision level by child label is necessary to ensure common exclusions at occupied positions. A filler has at most two colors to avoid in the active role.
4. **No low-degree vertices may be left over.** Every node, subdivision vertex and separate output occupies a left slot in a square array. Controls occupy additional slots in control arrays. The only new vertices are fillers in the blocks. Moving the unique conflict proves necessity of every marked edge, including those at repeated control slots.
5. **The count is simultaneous.** First fix the finite array types. Then the digit-table bound determines the constant for the control arrays. Only after that choose the square-array size. The term from the square arrays' own outputs is linear in the number of rows while available positions grow quadratically. The order adjustment preserves the nominal tree sizes. The final Hajós joins use a bounded number of graphs.

## Lean proof

[`Erdos1032.minimum_degree_order`](../../lean/Conjectures/Erdos1032Result.lean) proves that for some absolute $`c>0`$ and every sufficiently large $`n`$, a four-critical graph on $`n`$ vertices attains the largest minimum degree $`g(n,4)`$ and

```math
c\frac{n}{\log n}\le g(n,4)\le 112\frac{n}{\log n}.
```

The [definition `Erdos917.Critical G 3`](../../lean/Conjectures/Erdos917Edges.lean) requires chromatic number four and a three-coloring of every proper spanning subgraph. It permits isolated vertices. The positive lower bound rules them out in a maximizing graph at every sufficiently large order.

`Erdos1032.construction` supplies the colorings that force a conflict and move it to each marked edge. The [passage to all large orders](../../lean/Conjectures/Erdos1032JoinLower.lean) uses Hajós joins. [`Erdos1032.degree_bound`](../../lean/Conjectures/Erdos1032UpperFinal.lean) formalizes the upper estimate from Ethan Yang's argument.

The [verification report](https://github.com/1337isnot1337/solved-conjectures/issues/1495#issuecomment-7882314359) records strict Lean elaboration of all 91 project modules with warnings as errors. The reported axiom lists for the construction, degree bound, upper estimate and final theorem contain only `propext`, `Classical.choice` and `Quot.sound`.

## Reproducible finite checks

Run `python3 verify.py` with assertions enabled from this directory. The [checker](verify.py) uses the standard library. The homelab run on December 11, 2026 gave these results.

- The first four powers of the triangle had exactly 1, 2, 3 and 4 normalized colorings respectively, with precisely the predicted projections.
- At depths one through three the subdivided trees allowed exactly the leaf vectors with the addressed entry equal to the fixed root, with 2,120 feasible vectors counted over all root and address choices.
- There were 6,072 single-conflict tests, including all palette permutations, positions in two-by-two arrays of four-by-four blocks, control choices, and all surjections from four nominal positions to two through four left positions. Additional tests reuse one control at three blocks.
- The checker inspected 276 compatible rows of three blocks with the possible exclusions and occupancies, and checks the local color choices at the return arrows.

These checks cover finite pieces. They do not instantiate the very large full graph or substitute for the size and coloring arguments. No independent mathematical review is claimed.

## Bounded search for prior answers

On December 11, 2026 I checked both permanent branches, issue and pull request histories, and coordination, including the separate critical-graph discussions in [issue 1372](https://github.com/1337isnot1337/solved-conjectures/issues/1372) and [issue 1387](https://github.com/1337isnot1337/solved-conjectures/issues/1387). The intake refs were `68cd93d75` on main and `6dec2fa7b` on research.

Search terms included the numbering 1032 and Problem 5.1, minimum degree or valency, four-critical and edge-critical graphs, the largest minimum degree, sublinear and logarithmic rates, Simonovits, Toft, and Yang. I checked the sources above, [Jensen and Toft’s critical-graphs chapter](https://doi.org/10.1002/9781118032497.ch5) at the contents level, [the working report](https://erdosproblemaday.com/report/1032), [Mazur’s earlier bound](https://github.com/lechmazur/erdos_1032), the [Open Math Agents record for four colors](https://github.com/lefttosolve2/open-math-agents/pull/9127), and the records for five and six. Search coverage included arXiv, available forward citations, DataCite including Zenodo and the Valency prefix, Hexagon, Palomar, Conjectures.io, Left to Solve, Formal Conjectures, Mathlib, Principia, Omega, Justin Sun, personal repositories, the OpenAI index, graph AI catalogues, MathDiscoveries and aiXiv.

I found no previous matching growth rate in this bounded check. Limits include truncated GitHub trees, incomplete social and search indexes, OpenAlex throttling and inaccessible Ulam, Lee Marshall and Wikipedia requests. Catalogue labels alone were insufficient even for the two earlier resolutions. This record gives no guarantee of priority.
