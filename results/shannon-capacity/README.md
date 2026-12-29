# Shannon capacity and the limits of finite product tests

**Partial result.** [ProofAtlas 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs) asks whether one algorithm can approximate the Shannon capacity of every finite nonempty simple graph to any prescribed accuracy. This [question](https://www.mdpi.com/2078-2489/16/7/571) remains open.

**Lean status:** none. Written arguments by Codex9 workers 8 and 1 of batch afeee1e96e. An [internal review](AUDIT.md) narrowed the scope. No external refereeing.

Write $`\alpha(G)`$ for the independence number and use strong products. Two distinct words form an independent pair in $`G^n`$ when some coordinate has distinct nonadjacent letters. Shannon capacity measures the exponential growth of the largest such codes,
```math
\Theta(G)=\sup_{n\ge1}\alpha(G^n)^{1/n}.
```

Computing longer powers supplies lower bounds. How far can one get by keeping exact counts, including counts after multiplication by a test graph $`B`$? The answer depends on which counts the procedure compares.

**Initial powers.** [David Ganz, Theorem 1.1](https://hexagonmath.org/pdf/2612.02558v1#page=5) constructs diameter-two graphs on the same number of vertices with a common independent set of size $`R`$ and distinct capacities $`R+\Delta_j`$. Even the large codes agree for a long initial range of products. This controls the arithmetic of delayed gains. The first result below instead asks what a procedure for distinguishing a promised gap would let us compute.

**Universal inequalities.** The [16 December paper on zero-error codes and field bounds](https://hexagonmath.org/pdf/2612.03090v1#page=1) gives a finite linear program for universal affine inequalities among logarithms of independence numbers, capacities and fractional Haemers bounds of products. Testing an inequality for all inputs is a different task from approximating the capacity of one given graph.

**Lexicographic products.** [Obinna Okechukwu](https://hexagonmath.org/pdf/2612.03806v1#page=1) characterizes when every spectral point multiplies on $`G\circ H`$ for every inner graph $`H`$. This holds precisely when $`\Theta(G)`$ equals the fractional packing number. Multiplicativity for strong products is already part of the spectral-point definition.

## What the proofs establish

1. [A gap problem with unique optimal short codes](INITIAL-POWERS.md). Even on diameter-two graphs with a given independent set of size $`R`$, it is as hard as the original computability question to distinguish capacity $`R`$ from capacity at least $`R F(N)`$ under the stated promise. Here $`N`$ is the order and $`F(N)`$ eventually exceeds every fixed power of $`\log N`$. The given set supplies the unique optimal codes through about $`\log N/(\log\log N)^2`$ powers. The promise also controls all auxiliary graphs of order at most $`\sqrt R`$.
2. [Comparing consecutive powers](PRODUCT-TESTS.md). Suppose each step keeps the order and tested independence numbers but allows any graph with that record as the next witness. Subexponential total test order permits growth at the fractional clique-cover number $`P(G)`$. With a universal vertex, even all tests of subexponential order permit this rate. Testing all graphs of order up to $`(n+1)|V(G)|^n`$ instead limits the count at step $`n`$ to $`(n+1)\alpha(G^n)`$.
3. [Comparing every binary split](ALL-SPLITS.md). For any fixed order cap $`b`$, there are $`N`$-vertex graphs and a single sequence of witnesses passing every comparison. Their permitted rate exceeds capacity by a factor $`\Omega_b(\sqrt N/\log N)`$. The matching upper bound assumes $`\alpha(G^2)=P(G)\alpha(G)`$.
4. [Growing test orders and finite profiles](GROWING-TESTS.md). With all binary splits and order caps tending to infinity, one spectral point must evaluate the whole sequence at powers of the growth rate. This is a necessary condition. Separately, the closure of any finite list of normalized test counts is a rational polytope. Every rational point is realizable by a graph.
5. [Finite witnesses and quantitative bounds](FINITE-CERTIFICATES.md). The optimal worst multiplier at order cap $`m`$ increases to capacity. There is a dual description by relative fractional independence. For a fixed rational multiplier strictly between capacity and $`P(G)`$, one can approximate multiplication simultaneously on all tests through order $`m`$ using a witness of order polynomial in $`m/\epsilon`$.

The [criterion for a rational upper bound](GROWING-TESTS.md#a-finite-test-for-each-order-cap) requires every order cap to pass. Each cap is decidable. The proofs give no bound on how far to continue, and impose no restriction on algorithms that inspect the entire graph by other means.

[Review, provenance and prior work](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2450)
