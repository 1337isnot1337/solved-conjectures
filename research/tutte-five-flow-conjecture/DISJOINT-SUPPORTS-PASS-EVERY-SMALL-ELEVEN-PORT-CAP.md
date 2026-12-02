# Disjoint boundary supports pass every small eleven-port cap

The balanced projective five-flow types on eleven labeled ports admit a partition into two sets such that **every feasible cubic cap with at most eleven ordinary vertices realizes at least four types in each set**. In particular, the condition that each shore of an eleven-edge cut extend through every feasible cap of order at most nine permits disjoint abstract supports. The theorem concerns the information in the cap tests. Whether a pair of actual cubic shores can realize such disjoint supports remains open. [Opposite-pair lower bounds for actual shores](OPPOSITE-PAIR-REQUIREMENTS-ON-ELEVEN-PORT-SHORES.md).

Orient all terminals outwards. A boundary type is a vector of eleven nonzero elements of $`\mathbb F_5`$ of sum zero, modulo common nonzero scaling. Reversing the orientation of the whole boundary scales by minus one and hence preserves its type. A cap is a cubic graph fragment with those eleven labeled terminals. Parallel edges, loops, and direct wires between two terminals are allowed. Write $`S_Q`$ for the types of its nowhere-zero flows. A feasible cap has nonempty support. A smaller bridgeless closure of a shore in a minimum five-flow counterexample gives a type in the intersection of the shore and cap supports. We allow every feasible cap in the order range, including those for which the smaller-closure argument imposes no condition.

## The support of a single cap

Remove any component without terminals from a feasible cap. The restriction of any witnessing flow supplies a flow on that component independently of the boundary. Every remaining component has at least two terminals, by conservation. Write $`c\le5`$ for their number, counting a direct wire as one component, and $`v\le11`$ for their total number of cubic vertices. Fix a witnessing flow. Independent rescalings in the components yield $`4^{c-1}`$ projective types, which is at least 64 when $`c\ge4`$.

For $`c\le3`$, choose one dependent terminal per component and vary all the other $`k=11-c`$ currents over $`\mathbb F_5^\times`$. The dependent terminal current is minus the sum of the others in its component. In each component with ordinary vertices take a spanning tree on those vertices and keep the cotree currents fixed at their witnessing values. The tree currents are now uniquely determined affine-linear forms in the free terminal currents, by summing the conservation law on one side of each tree edge. Their values and the dependent terminal must be nonzero. A component with $`v_i`$ ordinary vertices gives $`v_i-1`$ tree forms and one terminal form. A direct wire needs no test, since its dependent terminal is the negative of its free terminal. The product of all tested forms has total degree at most $`v`$ and takes a nonzero value at the witness.

Reduce the product modulo $`x_i^4-1`$ in each variable. The reduced polynomial has the same evaluations on the four-element grid and total degree at most $`v`$. For its lexicographic leading monomial $`x^a`$, at least $`\prod_i(4-a_i)`$ grid points give a nonzero evaluation. Indeed, first restrict the other coordinates to points where the highest coefficient in the first variable is nonzero. The one-variable root bound leaves at least $`4-a_1`$ choices for that variable, and induction applies to its highest coefficient. Each $`a_i`$ is between zero and three, with $`\sum_i a_i\le v`$. Since $`4-a\ge4^{1-a/3}`$ for those four exponents, the polynomial is nonzero on at least $`4^{k-v/3}`$ grid points. They give distinct signed traces. At most four belong to any single projective type. Thus for $`c\le3`$ we have

```math
          |S_Q|\ge4^{10-c-v/3}\ge4^{10/3}>64 .
```

Together the two cases give a uniform lower bound of 64.

## Counting cap diagrams and coloring the types

Give each cubic vertex a cyclic order of its darts. With labeled vertices, three numbered darts per vertex and eleven fixed terminal ends, every diagram is a perfect matching of the $`3v+11`$ ends. Thus $`v`$ is odd. Relabeling vertices and cyclically rotating their darts gives an action of order $`3^v v!`$ on the diagrams in which all components contain a terminal. This action is free. An automorphism fixing a terminal fixes the dart it meets and its vertex, unless that terminal belongs to a direct wire. A fixed dart fixes its two cyclic successors, so this propagates throughout each component with vertices. Each ordinary cap admits a cyclic ordering, so the number of cap tests is at most

```math
         \sum_{v=1,3,5,7,9,11}\frac{(3v+10)!!}{3^v v!}<2^{47}.
```

Color every projective type independently red or blue with equal probability. Fix 64 types in each feasible cap support. The probability that fewer than four of them are red or fewer than four are blue is $`2\sum_{j=0}^{3}\binom{64}{j}/2^{64}`$. The binomial sum is 43,745. By the union bound the probability of a failure at any cap is less than $`43{,}745/65{,}536<1`$. Some partition therefore supplies four witnesses of each color to every cap simultaneously.

There is also a finite deterministic construction. Enumerate the labeled matchings and their flows, normalize each trace to first entry one, and retain the first 64 distinct types in lexicographic order for every distinct feasible cap support. Visit the projective types in order. At each step choose the color minimizing the conditional expected number of failing supports, breaking ties in favor of red. Each expectation is an explicit sum of binomial tails for the remaining uncolored types. The initial expectation is less than one, each choice can only decrease it, and the final number of failures is an integer. This establishes the construction without requiring the enumeration to be practical.

For eleven-port shores, any overlap proof using these caps must exploit information beyond the separate existence of extending traces. Constraints relating flows on the same shore, or additional features of the physical graph, could still force an overlap.
