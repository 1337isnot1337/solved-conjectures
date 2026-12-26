# Recovering all eight-port counts from smaller four-edge-connected graphs

Let $`Q`$ be a simple four-edge-connected quintic graph and $`e=uv`$ an edge whose endpoints are incident with no edge of a nontrivial four- or five-cut. Write $`F(G)`$ for the number of nowhere-zero ternary flows, counting a flow and its reversal separately. Cut out $`u,v`$, leaving eight labelled ports. The full boundary response of this exterior can be recovered by evaluating $`F`$ on **43 four-edge-connected graphs on one fewer vertex**, regardless of the order of $`Q`$. Four of the measurements can be chosen to give $`F(Q)`$ directly.

For a collection $`A`$ of at most two disjoint pairs of ports, join each pair into an edge. Attach all the remaining ports to one new vertex. Denote the resulting graph by $`K_A`$. In particular $`K_\varnothing=Q/e`$. All ports are read with the same sign convention, pointing out from the exterior. A boundary word extends uniquely over the cap exactly when the signs are opposite on each paired set. Conservation at the new vertex then follows from global conservation. Each $`K_A`$ has $`|V(Q)|-1`$ vertices.

## Four ordinary flow counts give the exact restoration count

Let $`U`$ consist of the four ports formerly at $`u`$ and let $`\pi_1,\pi_2,\pi_3`$ be the three perfect matchings of $`U`$. Then

```math
2F(Q)=2F(K_\varnothing)-F(K_{\pi_1})-F(K_{\pi_2})-F(K_{\pi_3}).
```

Indeed a flow on the contracted graph restores $`e`$ uniquely when the sum at $`U`$ is nonzero modulo three. Of the possible integer sums of four signs only zero is divisible by three. A zero-sum word has exactly two positive signs and exactly two of the three matchings join opposite signs on both pairs. An unbalanced word passes none. This proves the identity even without the cut hypothesis.

Under the cut hypothesis all four graphs are four-edge-connected. The [eight-port cut theorem](A-SINGLE-FOUR-BY-FOUR-CUT-CONTROLS-THE-MATCHINGS-AT-A-QUINTIC-EDGE.md) identifies at most one four-against-four partition $`R\mid R^c`$ to test. A perfect port matching preserves four-edge connectivity exactly when it avoids pairs on the same ordinary owner and, whenever that partition exists, has a pair crossing it. The four $`U`$ ports have distinct owners and the four remaining ports have distinct owners. Moreover $`U\mid U^c`$ cannot be the prescribed partition, since putting each old root on its own side would give a nontrivial native cut of width at most four meeting $`e`$. Each $`\pi_i`$ therefore has an extension to a permitted perfect matching. If $`\pi_i`$ does not already cross $`R`$, the remaining four ports meet both shores and can be matched across. For any partial pairing with a permitted completion, replacing its unpaired ports by a vertex of degree at least four preserves four-edge connectivity. For a cut with ordinary vertices on both sides, a completed pair crosses at most once and uses one unpaired port opposite the new vertex. Cuts isolating the new vertex have its full degree. The contracted graph itself is four-edge-connected by contraction.

Thus a smallest counterexample must satisfy an **equality of positive ordinary flow counts** at every such edge. Strict inequality $`2F(K_\varnothing)>\sum_i F(K_{\pi_i})`$ at one edge already gives a native flow. Merely knowing that each of the four counts is positive does not decide this inequality.

## One boundary matrix for every such graph

The number of positive signs among the eight ports is one, four or seven, by conservation modulo three. Identify a word with its simultaneous reversal and record the total count in that orbit. There are eight orbits with a single minority sign and 35 with four of each. For a partial pairing $`A`$ put a one in the column of a word orbit when the signs differ on all its pairs, and zero otherwise. The dot product of this row with the 43 orbit counts is exactly $`F(K_A)`$.

Here is a single list of measurements that works even if some exterior vertices each own two ports. The pairs on a common ordinary owner form a matching. Each of those pairs lies on one shore of $`R`$, since the partition is induced by ordinary vertices. Extend these pairs to a perfect matching $`P`$ within the two shores. If the partition is absent, first extend to any perfect matching $`P`$, and then choose a four-set $`R`$ that is the union of two of its pairs. Renumber the ports so that

```math
P=\{01,23,45,67\},\qquad R=\{0,1,2,3\}.
```

Use the empty row, every single pair outside $`P`$, and every pair of disjoint pairs outside $`P`$ whose four endpoints constitute neither $`R`$ nor $`R^c`$. Each allowed two-pair choice completes to a perfect matching avoiding $`P`$ and crossing $`R`$. If it already crosses, at most one of the three completions on the other four ports uses a forbidden pair, since the forbidden pairs are disjoint. Otherwise there is one chosen pair in each shore, and the remaining two ports on each side can be matched across. A single pair can always be extended to an allowed two-pair choice, for example by choosing a disjoint crossing pair. All these one-vertex caps are consequently four-edge-connected.

The resulting zero-one matrix has rank 43 over the rationals. For a reproducible integer certificate, order the columns first by the singleton positive port and then by the four positive ports containing port zero, lexicographically. Order the rows by number of pairs and then lexicographically. Scan in this order and retain a row whenever it raises the rank modulo 101. The first 43 retained rows have integer determinant

```math
-4\,696\,546\,738\,176\equiv79\pmod{101}.
```

The [certificate](verify_eight_port_flow_recovery.py) constructs the rows from the opposite-sign rule and computes this determinant a second time by fraction-free integer elimination. This is one fixed boundary calculation. Solving the rational system recovers the counts for the actual graph, including their magnitudes and their zeros. One may start with the four restoration measurements instead. Their rows are independent since the three two-pair rows on the three balanced $`U`$ types have the invertible pattern of zeros on the diagonal and ones elsewhere, and all three rows vanish on a singleton word. Extend the four rows to a basis from the spanning list. The replay also enumerates orientations of $`K_6`$ and of each smaller cap independently. Its four restoration measurements are $`152,48,48,48`$, giving 80 flows on $`K_6`$.

The finite list recovers all signed responses with the original exterior intact. The unresolved global step is to force positive mass on a word unbalanced at $`U`$ for every minimum candidate. Numerical information is needed for this use of the list. For example, the formal boundary weights that equal one on every separately balanced word and zero elsewhere give positive counts on **every** cap used here. To see positivity, extend its partial matching arbitrarily to a perfect one. Orient pairs inside either bank in opposite signs. There are an even number of cross pairs, so orient half each way to balance both banks. These formal weights give zero on the restoration test, with no claim that a minimum graph realizes them.
