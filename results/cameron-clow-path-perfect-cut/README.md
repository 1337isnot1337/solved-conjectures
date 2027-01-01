# Cameron–Clow path-perfectness with a forbidden path and three isolates

**Lean status:** partial. For vertex-critical graphs in this class with independence number at least five, Lean proves the cut criterion and gives a spanning path when the chromatic number is at most ten. See the [formalization notes](FORMALIZATION.md).

[Ben Cameron and Alexander Clow, §1.2, p. 3](https://arxiv.org/pdf/2506.19100v1#page=3)
ask which single forbidden induced graphs force path-perfectness.
The [earlier classification reduction](https://github.com/1337isnot1337/solved-conjectures/blob/0539744d6fe7642ede2aa08a14ea0748c34bf455/research/erdos-hajnal-odd-cycle-chromatic-span/FORBIDDEN-GRAPH-CLASSIFICATION.md)
left the disjoint union of a three-vertex path and three
isolates. Here is a partial answer for that exclusion.

## Two theorems

Let $G$ be a finite nonempty simple graph with no induced
$`P_3+3P_1`$.

1. If $G$ is vertex-critical, it has a spanning path if and
   only if $`c(G-S)\le |S|+1`$ for every vertex set $S$.
   Here $c$ counts connected components. When
   $`\alpha(G)\ge5`$, one test suffices. Choose any maximum
   independent set $I$. At least $|I|-1$ vertices must each
   have at least two neighbors in $I$, and this is sufficient.
2. If $`\chi(G)\le10`$, then $G$ is path-perfect. For every
   nonempty induced subgraph $H$ there is a simple path $P$
   in $H$ with $`\chi(H[V(P)])=\chi(H)`$. The path need not
   be induced.

Indeed, a smallest induced subgraph of $H$ of full chromatic
number is vertex-critical, meaning that each vertex deletion
lowers the chromatic number. A spanning path in that subgraph
works. Conversely, in a vertex-critical graph any path
attaining the chromatic number must span it.

The unrestricted classification remains open. A counterexample
in this class would have a vertex-critical induced witness
with chromatic number at least eleven and a cut of the form
described here.

## Proof and checks

1. [Clique branches and private colorings](PATH-THREE-THREE-ISOLATES.md)
   give the decomposition and the first six forced connectors.
2. [The cut criterion](TRACEABILITY-CUT.md) constructs a longer
   cycle or recovers a cut from the missed component.
3. [The forced forest](OMISSION-FOREST.md) gives a strict Hall
   inequality for roots of the omission trees.
4. [Group capacities and the ten-color bound](TEN-COLORS.md)
   exclude the remaining cuts through ten colors.

[Source, scope and self-audit](AUDIT.md) · [Finite checks](verify.py) ·
[Open issue #1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794)

Written proof with supplementary checks. No independent review of
these new theorems is claimed.
