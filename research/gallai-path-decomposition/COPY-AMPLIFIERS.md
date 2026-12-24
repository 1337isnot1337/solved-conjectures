# Copy amplifiers for simultaneous endpoint exposure

This gives a smaller-counterexample test for the even/even terminal lock in [Gallai's path decomposition conjecture](README.md). It also gives a many-port amplification with a bounded total error.

## Double a marked pair

Let $`H`$ be a connected graph of order $`h`$ with distinct marked vertices $`u,v`$. Write $`H^+`$ for the graph with one leaf at each mark, and set $`a=p(H^+)`$. Join two disjoint copies of $`H`$ by the edges between corresponding copies of $`u`$ and of $`v`$; call the result $`J`$. Then
```math
p(J)\ge 2a-2.
```
Cut the two connector edges of any path partition into leaf stubs. The result is two partitions of $`H^+`$ of total size $`p(J)+2`$. In particular, when $`h`$ is odd, failure of $`p(H^+)\le(h+1)/2`$ gives a counterexample on $`2h`$ vertices. Since $`p(H^+)\ge p(H)`$, in the tight case $`p(H)=(h+1)/2`$ the condition is exactly that some minimum partition of $`H`$ exposes **both** marks. The exposures need not be on different paths: fresh leaves can be appended to different ends of a single path. Conversely a partition of $`H^+`$ within the tight budget cannot have any singleton leaf path, since deleting it would violate tightness. The exact two-copy formula also follows by specializing the [ring identity](CONNECTOR-RINGS.md) to two identical sides.

In a minimum-order, minimum-edge counterexample $`G`$ with the [two tight odd sides of a two-edge cut](TWO-EDGE-CLOSURES.md#a-terminal-lock-on-two-tight-odd-sides), neither side admits simultaneous exposure. Doubling either side therefore gives a counterexample. Each side must have at least $`|V(G)|/2`$ vertices by minimality, so the orders agree. Since both are odd, $`|V(G)|\equiv2\pmod4`$. The same comparison for the number of edges gives $`2|E(A)|+2\ge |E(A)|+|E(B)|+2`$ and the reverse inequality with $`A,B`$ exchanged. Hence the two sides have equal edge counts and we may choose a smallest counterexample with identical sides in this case.

On each side, exposing one port, attaching its leaf and leaving the other leaf edge as a singleton gives a separated optimum for the two-leaf augmentation. Its cost is exactly one above the original optimum because simultaneous exposure is impossible. The ring identity thus gives $`p(G)=p(A)+p(B)=|V(G)|/2+1`$. Whether such a pair of sides can occur remains open.

## Exact growth with any number of ports

Take a connected graph $`H`$ of order $`h`$ with $`m\ge2`$ labeled stubs, assigning each stub to an original vertex; several may be assigned to the same vertex. Its leaf augmentation $`H^+`$ gives each stub a different fresh leaf. Let $`a=p(H^+)`$. Fix a minimum partition of $`H^+`$ with $`b`$ paths containing two stubs. Since a stub edge touches a leaf, no path can contain more than two.

For any odd prime $`\ell\ge m`$, take $`r=\ell+1`$ disjoint copies of $`H`$. Choose $`m`$ distinct factors of the [classical patterned perfect one-factorization](https://users.monash.edu.au/~iwanless/papers/P1FfamiliesJCTA.pdf) of the complete graph on the copy indices. For a factor assigned to a stub, connect the designated vertex in each copy to its counterpart in its matched copy. This gives a connected simple graph $`J_r`$ of order $`rh`$: the union of two factor matchings is a spanning cycle on the copy indices, and different stub labels use disjoint pairs of copy indices, avoiding parallel edges even for repeated attachment vertices. Then
```math
r(a-m/2)\ \le\ p(J_r)\ \le\ r(a-m/2)+2b.
```

For completeness, on $`\{\infty\}\cup\mathbb Z_\ell`$ the factor indexed by $`j`$ pairs $`\infty`$ with $`j`$ and pairs all other $`x`$ with $`2j-x`$. An alternating component for two distinct factors that avoids $`\infty`$ would be invariant under a nonzero translation modulo $`\ell`$ (take two alternating steps). This would include all residues, including a residue paired with infinity, which is impossible. Hence their union is Hamiltonian.

For the lower bound, cut all $`rm/2`$ connector edges into stubs in a global partition; its local costs total at least $`ra`$. For the upper bound, put the chosen minimum partition in every copy and replace matched stubs by their true connector. For a path containing no stub there are $`r`$ unchanged copies. For a one-stub path, the relevant matching pairs its copies to make $`r/2`$ simple paths. For a two-stub path, the two matchings produce one simple cycle through all $`r`$ copies, each visited exactly once. The segment in a copy can be a single original vertex when both stubs are at that vertex. It still gives a simple cycle since $`r\ge4`$ and vertices in different copies are distinct. Replace that cycle by two paths. If the three kinds of paths number $`a_0,a_1,b`$ locally then $`a=a_0+a_1+b`$ and $`m=a_1+2b`$; the constructed count is $`ra_0+ra_1/2+2b=r(a-m/2)+2b`$.

In particular if $`a\gt\lfloor(h+m)/2\rfloor`$ then every such $`J_r`$ violates Gallai. This does not assume that the stub vertices are all different or that optimal partitions in different copies are compatible. It shows how an exact marked cost can force a linear violation with a bounded gluing overhead. It is not an upper bound on $`a`$ or an unrestricted solution.

[Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012) gives the classic connected-copy amplification for an ordinary Gallai defect. [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) records related marked and parallel two-link amplifiers. The present application concerns tight odd cut sides and tracks the growth for repeated as well as distinct ports using a standard one-factorization.

[Reproducible checks](verify_copy_amplifiers.py).
