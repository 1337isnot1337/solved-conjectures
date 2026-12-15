# An obstruction to compressing every five to a prescribed unit

[ProofAtlas importance rank 219](https://www.proofatlas.ai/open-problems/#problem-tutte-5-flow-conjecture) · [Tracking issue 362](https://github.com/1337isnot1337/solved-conjectures/issues/362#issuecomment-7717856066) · [Checker](check_compression.py)

**Scope, 14 December 2026.** [Tutte's conjecture](https://doi.org/10.4153/CJM-1954-010-9) asks for a nowhere-zero integer 5-flow on every finite bridgeless graph. [Seymour](https://doi.org/10.1016/0095-8956(81)90058-7) gives a 6-flow. Here we disprove an intermediate assertion about converting an **arbitrary given** 6-flow, and give a criterion for that conversion. The example has a 4-flow. The conjecture remains open.

## The precise assertion

Orient the edges of a bridgeless cubic graph $G$ to make a given nowhere-zero integer 6-flow $f$ positive. Put $`M=\{e:f(e)=5\}`$. At either end of an edge of $M$, the other two edges have opposite incidence direction to that edge and their magnitudes sum to five. In particular $M$ is a matching.

[Zhou, *Cyclic Matching Constraint Network D*, 16 July 2026](https://doi.org/10.5281/zenodo.21386451), Lemma 3 on pp. 11–12, called Lemma 4.3 in the application on p. 14, would give a new conserved assignment $y$ with

```math
y_e=1\quad(e\in M),\qquad
y_e\in\{-4,-3,-2,-1,1,2,3,4\}\quad(e\notin M).
```

Indeed the divergence prescribed for the adjustments off $M$ exactly offsets lowering the values on $M$ from five to one. The proof passes from the admissible adjustments on a remaining edge to their integer interval hull. That hull includes $-f(e)$, which leaves zero on the edge. In fact the relaxed problem always has a fractional solution $f/5$ and hence an integer solution by integral circulation rounding. The omitted value matters.

## An exact test in two steps

**Step 1. Modular extension.** A signed integer solution exists if and only if a nowhere-zero flow over $\mathbb F_5$ exists with the same prescribed units. Reduction gives one direction. Conversely take the representatives $`z_e\in\{1,2,3,4\}`$ of a modular solution. Seek a circulation of the form $z-5w$, fixing $w=0$ on $M$ and imposing $0\le w_e\le1$ elsewhere. The required divergence of $w$ is the integral vector $\partial z/5$, using outgoing minus incoming. The vector $(z-f/5)/5$ is feasible. Round it to an integral solution by adjusting around undirected cycles of fractional edges, increasing along the traversal and decreasing against it until some edge reaches an integer. A nonempty fractional forest would have a leaf with nonintegral divergence, so the procedure finishes. The two allowed lifts on each free edge are both nonzero.

**Step 2. Suppression.** In $G-M$ suppress vertices of degree two. Treat components consisting entirely of degree-two vertices separately. The remaining cubic multigraph $H$ has as vertices the original vertices disjoint from $M$. Each edge of $H$ corresponds to a path, possibly returning to its start. Mark it if the path has an internal vertex. Put $\sigma_v=\mathrm{outdeg}_f(v)-\mathrm{indeg}_f(v)$ at the vertices of $H$, so $\sigma_v=\pm1$.

Use the orientation of $f$ on unmarked edges and any orientation on marked edges. The test is to find a value $g$ on each edge of $H$ with

```math
\partial g(v)=2\sigma_v\pmod5,\qquad
g_e\in
\begin{cases}
\{-1,0,1\} &\text{on marked edges},
\\ \{-2,-1,0,1\} &\text{on unmarked edges}.
\end{cases}
```

To prove this, subtract $1/2=3$ in $\mathbb F_5$ from each value of $y$ off $M$, in the original orientation. At a degree-two vertex the two remaining values sum to one, since they have the same incidence direction and the matched edge carries one in the opposite direction. The centered values sum to zero there. Neither old value can equal one, as that would force the other to vanish. Thus the centered values belong to $`\{-1,0,1\}`$ and continue as a single signed value along the suppressed path. Along an unmarked edge the only forbidden centered residue is $-3=2$. At a cubic vertex the change in divergence is $-3\sigma_v=2\sigma_v$ modulo five. Conversely, expand each path with its single centered flow, reversing signs as needed, then add three on each original edge off $M$ and give $M$ value one. On a degree-two cycle use zero centered values throughout. This recovers a nowhere-zero modular extension.

One can implement the test by designating some unmarked edges to carry $-2$ and subtracting their divergence from the demands. Choose an integer representative $b_v$ of each remaining demand modulo five, of magnitude at most the remaining degree. For fixed choices, the residual problem is an ordinary unit-capacity transshipment. It is feasible exactly when $|\sum_{v\in S} b_v|\le|\delta(S)|$ for every subset $S$, counting only remaining edges in the cut. This follows by using two opposite unit arcs per edge and integral max flow with a supersource and supersink. The cut for the entire vertex set enforces balance, and opposite uses cancel.

## A structural obstruction when all paths are marked

Take the values of $g$ as ordinary integers from $-1$ to $1$. At a vertex $v$, multiply the three outward incidences by $\sigma_v$. Their sum is two modulo five, so the only multisets are

```math
\{1,1,0\}\qquad\text{or}\qquad\{-1,-1,-1\}.
```

Call these types I and II. On an edge with opposite endpoint signs, the normalized incidences agree, so the types must coincide. On a same-sign edge the normalized incidences are negatives of one another. Two type II ends are impossible, and two type I ends force zero.

Consequently, if the opposite-sign edges connect $H$ and some vertex has two same-sign neighbors, compression fails. Connectivity would force a single type everywhere. A same-sign edge excludes type II, and two same-sign neighbors would require two zero entries at one type I vertex.

More generally there is an exact matching test once types are chosen. They must be constant on opposite-sign components. There can be no same-sign edge between two type II vertices. The same-sign edges joining two type I vertices must form a matching. Delete their endpoints from the type I vertices. Those left must have a perfect matching using opposite-sign edges. Necessity follows by inspecting the zero edges. For sufficiency, use both matchings as zeros and assign all other normalized entries the nonzero value of their type. The sign and type conditions ensure consistency on every edge.

## A 16-vertex counterexample to the prescribed compression

Each two-character word below is a directed edge. The following line in each block gives the positive flow values, in order.

```text
B0 A0 B1 C1 92 b2 9a 3c 3b 4a 4B A5 a5 6A 6c C7 c7 8C 8b
 2  3  2  3  2  3  3  3  2  1  4  1  4  4  1  1  4  4  1

03 16 24 58 79
 5  5  5  5  5
```

At each digit vertex the two smaller values add to five. At $A,B,C$ the respective outgoing pairs sum to $4,4,4$, and at $a,b,c$ the incoming pairs sum to $4,3,4$. These equal the respective third values. The graph is simple, cubic and Hamiltonian with cyclic order `A03b24B1C85a97c6`, so it is bridgeless. After removing the last five edges the graph is a subdivision of a triangular prism, hence still connected and bridgeless. Every core edge is marked. The signs are positive on $A,B,C$ and negative on $a,b,c$. The opposite-sign edges form the path

```math
B-a-A-c-C-b.
```

The same-sign edges form the two paths $A-B-C$ and $a-b-c$. The structural obstruction applies. This refutes the load-flow assertion even under the connectivity and bridgelessness conditions used in its proof.

The obstruction is specific to the prescription. For example, reversing just the last prescribed unit gives the following signed integer 5-flow in the same edge order.

```text
 2 -1  2 -1 -2  3  1 -3  4 -3  4  3 -2  2 -1  3 -4  2 -1
 1  1  1  1 -1
```

The Hamilton cycle also gives a proper 3-edge-coloring by alternating two colors along it and using the third on the complementary matching. Orient the two bicolored cycle systems given by colors one and two, and by colors one and three, respectively. Adding the first signed unit flow to twice the second gives a nowhere-zero 4-flow.

## Checks and scope of the search

Run `python3 research/tutte-5-flow/check_compression.py` from the repository root. The [standard-library checker](check_compression.py) verifies both flow vectors and the Hamilton cycle directly. Independently of suppression, it fixes the prescribed units, chooses a spanning tree of the residual graph and tests all $4^4=256$ assignments of nonzero residues to its cotree edges. Conservation at successive leaves uniquely determines the remaining values. None extends without a zero. This is a finite cross-check of the hand proof. No independent mathematical review or formal verification is claimed.

The source PDF used above has SHA-256 `2256a77b4a799cd9619d297e406314783c7ad2a0a93b4f194bfb9d972209c69c`. The bounded screen included both catalogues, issue and PR matches, the [previous status note](2026-12-11-status.md), [Li and Su](https://www.ort.shu.edu.cn/CN/10.15960/j.cnki.issn.1007-6093.2025.03.006), subsequent literature and citations, DataCite, Semantic Scholar, formal-conjecture records and indexed results registries. OpenAlex throttled part of the search. This does not establish priority. The [prescribed half-flow-pair approach](https://github.com/1337isnot1337/solved-conjectures/tree/611cc0c89e58bc48b076d101d06d5cdf25d775ea/results/tutte-five-flow-short-cycle-factors) has different constraints. It remains to find a construction that can choose favorable starting data or vary the obstacle values without losing nonvanishing elsewhere.
