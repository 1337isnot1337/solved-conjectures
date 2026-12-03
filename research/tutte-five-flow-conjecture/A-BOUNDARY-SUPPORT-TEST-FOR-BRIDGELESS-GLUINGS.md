# A boundary-support test for bridgeless gluings

Let $`H`$ be a connected cubic fragment with $`p\ge3`$ labelled ports and a bridgeless cap obtained by joining all the ports to a new vertex. Let $`b_j`$ count the distinct outward nowhere-zero five-flow traces with exactly $`j`$ currents in $`\{1,-1\}`$ and $`p-j`$ in $`\{2,-2\}`$. If
```math
     \max_{\substack{u,v\ge0\\u^2+v^2=1}}
         \sum_{j=0}^p b_j u^j v^{p-j}<2^{p/2},
```
then one can construct a bridgeless cubic graph without a five-flow by matching the ports of boundedly many copies of $`H`$. Another sufficient condition is that fewer than $`2^{p/2}`$ distinct binary port tuples occur after any antipodal map from $`\{\pm1,\pm2\}`$ to two signs.

The [random-gluing theorem and finite search](https://github.com/sashakolpakov/solved-conjectures/blob/f9f0a7187b5100d451ae68bd199e62680ace497e/research/tutte-three-flow/RANDOM-GLUING-OF-CONNECTED-CAPPED-FRAGMENTS.md) give the exact mean number of compatible boundary assignments, prove connectivity of the selected wiring, and specify an integer test for a sufficient copy count $`M`$. In a minimum counterexample on $`n`$ vertices such a certificate for a shore forces $`n\le M|V(H)|`$. A bound on $`n`$ still requires a suitable shore of controlled order. The conditions use feasible physical boundary tuples, each counted once regardless of its number of internal extensions.

If $`H`$ is a connected cyclic shore cut from a cyclically $`r`$-edge-connected graph with girth at least $`g`$, the [cyclic-connectivity and girth argument](https://github.com/sashakolpakov/solved-conjectures/blob/f9f0a7187b5100d451ae68bd199e62680ace497e/research/tutte-three-flow/RANDOM-GLUING-OF-CONNECTED-CAPPED-FRAGMENTS.md#preserving-cyclic-edge-connectivity-and-girth) produces a graph satisfying those same two lower bounds. In particular this applies at $`r=6`$ and $`g=12`$ for a cyclic shore of a smallest five-flow counterexample. To require those properties in the finite search, count only the vertex-$`p`$-connected simple wiring graphs with girth at least $`\max(r,g)`$.

The [mixed-fragment formula](https://github.com/sashakolpakov/solved-conjectures/blob/f9f0a7187b5100d451ae68bd199e62680ace497e/research/tutte-three-flow/RANDOM-GLUING-OF-CONNECTED-CAPPED-FRAGMENTS.md#different-fragments-in-the-same-wiring) also tests several supports at once. It gives abstract scalar-invariant six-port tensors for which every two-copy pairing succeeds and the separate rates both exceed one, yet a large connected mixed wiring has zero contraction.
