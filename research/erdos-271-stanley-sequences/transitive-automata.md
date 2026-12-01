# Ordered coverage forces a strict growth bound for transitive automata

Let a finite deterministic automaton read ordinary base-$`b`$ digits from most significant to least significant. The initial state $`o`$ has a loop on zero so leading zeros do not change membership. Delete inaccessible states and states from which acceptance is impossible, treating transitions into deleted states as forbidden.

**Theorem.** Suppose the remaining directed graph is strongly connected and the accepted integers form a finite-seed Stanley sequence $`S`$. If $`A`$ counts digit transitions between states and $`\rho`$ is its spectral radius, then $`\rho>\sqrt b`$. Consequently

```math
\#(S\cap[0,X))\asymp X^{\log_b\rho},
\qquad \log_b\rho>1/2.
```

The same strict inequality holds under just the ordered covering assumption that every sufficiently large integer has the form $`2y-x`$ with $`x,y\in S`$ and $`x\le y`$. A Stanley sequence satisfies this by using a diagonal pair at an accepted term. The theorem allows arbitrarily many states and arbitrary terminal states.

**Proof.** For a live state $`i`$, let $`K_i\subset[0,1]`$ consist of the real numbers with a base-$`b`$ fractional expansion that follows an infinite live path starting at $`i`$. These are compact, as continuous images of closed path spaces. Set $`F_{ij}=2K_i-K_j`$ and let $`L_{ij}`$ denote its Lebesgue measure.

Every $`z\in(0,1)`$ admits an ordered representation $`z=2y-x`$ in $`K_o`$ with $`x\le y`$. Indeed, represent $`\lfloor b^n z\rfloor`$ by an ordered integer pair. Both entries are at most the target and can be padded to $`n`$ digits. A subsequence of the pairs of digit strings converges prefix by prefix to two infinite live paths. After division by $`b^n`$ their values have the required order and reflection. In particular $`L_{oo}\ge1`$.

Splitting the two expansions by their leading digits expresses $`F_{ij}`$ as a finite union of translates of $`b^{-1}F_{i'j'}`$, one for each pair of live digit edges. The measures thus satisfy the componentwise inequality

```math
L\le b^{-1}(A\otimes A)L.
```

The initial zero loop and strong connectivity make $`A`$ primitive, hence its product matrix is primitive as well. All $`L_{ij}`$ are positive: each pair of states can reach $`(o,o)`$ in a common number of steps, giving a scaled copy of $`F_{oo}`$. Multiplication by a positive left Perron eigenvector gives $`\rho^2\ge b`$. If $`\rho^2=b`$, all the component inequalities must be equalities. At every fixed depth the resulting finite union has measure equal to the sum of its pieces' measures, by iteration. Distinct digit-prefix pairs therefore give pieces with intersection of measure zero, also when their terminal states differ.

This last conclusion is incompatible with the order of the covering pairs. Since $`F_{oo}`$ has positive measure, $`K_o`$ is uncountable. Choose two of its points $`0<y<x<2y`$, which is possible by taking sufficiently close distinct positive points in a compact subinterval away from zero. Then $`0<2y-x<1`$. Fix long enough prefixes at $`y`$ and $`x`$ that every pair of continuations still satisfies these strict inequalities. The image of this pair of prefixes has positive measure, being a scaled copy of its terminal $`F_{ij}`$. Every point of it also has an ordered representation by the first paragraph. All those ordered representations use different prefix pairs from this strictly reversed one. There are finitely many prefix pairs of this length, so a positive-measure overlap follows. This contradiction proves strict inequality.

Finally the number of accepted padded length-$`n`$ words is the initial row of $`A^n`$ multiplied by the acceptance indicator. By primitivity this is asymptotic to a positive constant times $`\rho^n`$. Monotonicity between consecutive radix powers gives the stated estimate. ∎

**Constant outdegree.** For the special case of at most $`m`$ live edges at every state and $`m^2=b`$, a direct count removes the connectivity assumption. There are at most $`m^n`$ accepted padded words of length $`n`$. Their ordered pairs, including diagonal pairs, can cover at most $`m^n(m^n+1)/2`$ integers, whereas every sufficiently large integer below $`b^n=m^{2n}`$ needs a pair in that range. This rules out the entire two-edges-per-state base-four search. The transitive theorem also covers variable outdegree where this simple bound need not hold.

**Automaticity and the proposed alternatives.** No finite-automaton Stanley sequence in any base can have Type 2 growth. Indeed, inverting the proposed term estimate gives a counting function of order $`\sqrt{X\log X}`$. At $`X=b^n`$ this would give $`u_n=\Theta(\sqrt n\,b^{n/2})`$. But the number of accepted padded length-$`n`$ words has rational generating function, by the finite matrix formula for the counts. Along the real axis as $`r\uparrow b^{-1/2}`$, positivity and the displayed estimate would force its value to be of order $`(1-\sqrt b\,r)^{-3/2}`$. This follows by summing $`\sqrt n(\sqrt b\,r)^n`$, or comparing it to the corresponding exponential integral. A rational function has integer pole order, a contradiction. Thus an automatic Stanley construction whose term growth violates Type 1 would disprove the finite-seed dichotomy outright.

**Counterexample route.** The argument uses strong connectivity when passing positive measure and equality to every pair of states. A transient initial state can feed several incompatible digit patterns. [Chen's base-four construction](https://doi.org/10.1016/j.crma.2017.12.013) illustrates how ordered coverage alone can occur at square-root growth when the leading digits have different rules. It contains progressions and hence does not give a Stanley sequence.

The graph-directed construction uses only compactness, Lebesgue measure and Perron–Frobenius theory. For general background see [Mauldin and Williams](https://doi.org/10.1090/S0002-9947-1988-0961615-4). The unresolved cases include reducible automata, other growth exponents, and sequences without a finite automaton.
