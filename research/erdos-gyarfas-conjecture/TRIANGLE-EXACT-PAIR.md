# Erdős–Gyárfás conjecture: exact port pair or a triangular root

**Status:** partial comparison theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Continues the [prescribed-pair test](PRESCRIBED-PORT-PAIR.md). This is a tied comparison, not an exclusion of the spanning case.

Let $`F`$ be the bipartite spanning-tie graph of order $`h`$, with three degree-two ports in one color class. Let $`Q`$ be its simple suppressed graph, with three marked edges all within the other original class. The minimum counterexample comparison has order $`2h-1`$ and size $`2(|E(F)|+1)`$. Write $`\mathcal D=\{4,8,\ldots\}`$.

For any chosen pair of ports, at least one holds: an exact-pair cycle of length in $`\mathcal D+2`$; a third-port-only cycle of length in $`\mathcal D-2`$; or a minimum counterexample of the same order and size whose cut vertex belongs to a triangle in each block.

More precisely, let $`xy`$ be the marker for the port $`k`$ not in the prescribed pair, and set $`K=Q-xy`$. If neither cycle witness occurs, every edge of $`K`$ lies on a cycle of one of two types after expansion to $`F`$:
- a cycle of length in $`\mathcal D+2`$ using just one of the two prescribed ports and avoiding $`k`$;
- a cycle of length in $`\mathcal D+2`$ using all three ports.

For a marked edge of $`K`$, “lies on” means both edges of its expanded two-edge path lie on the lifted cycle.

## Triangle replacement

Replace the edge $`xy`$ in $`Q`$ by fresh vertices $`s,t,z`$ and the five edges $`xs,st,ty,sz,zt`$. Call the graph $`L`$. The only vertex below degree three is $`z`$, of degree two. The internal triangle is odd, and every simple cycle that uses both the gadget and $`K`$ uses one simple $`x`$–$`y`$ path in $`K`$ and an $`x`$–$`y`$ gadget segment of length $`g=3`$ or $`4`$. There are no other cycle types; entering and leaving at the same port would repeat that port or yield a cycle entirely in the gadget.

Along an $`x`$–$`y`$ path in $`K`$, its length $`\ell`$ has the same parity as the number $`\mu\in\{0,1,2\}`$ of marked edges on it, since $`x,y`$ have the same original color. If $`\ell+g`$ is dyadic, then $`g=3`$ implies $`\mu=1`$. Expanding to $`F`$ gives length $`\ell+\mu+2=\ell+3`$, a forbidden dyadic cycle. If $`g=4`$, then $`\mu`$ is even. For $`\mu=2`$, expansion again gives the same dyadic length; for $`\mu=0`$, the gadget path length four is replaced by length two, so the expanded cycle length is $`d-2`$, not necessarily forbidden. Thus a dyadic cycle of $`L`$ can occur in this additional case. The precise valid comparison is the following strengthened alternative: **either the exact prescribed pair occurs, or $`F`$ has a simple cycle of length in $`\mathcal D-2`$ containing only $`k`$, or the tied triangular-root counterexample exists.**

Indeed the only remaining dyadic cycles of $`L`$ lie in $`K`$, where they must use both remaining markers and expand to $`\mathcal D+2`$ cycles with the exact pair. If neither the exact pair nor the new single-port short cycle occurs, $`L`$ is dyadic-cycle-free. It has $`h`$ vertices and $`|E(F)|+1`$ edges: $`Q`$ had $`h-3`$ vertices and $`|E(F)|-3`$ edges, and replacement adds three vertices and four net edges. Doubling at $`z`$ then gives an unrestricted minimum counterexample of tied order and size, with the required two triangles. This uses [Ducoffe–Dumitru's one-defect duplication](https://arxiv.org/html/2609.28594v1), but not a strict order comparison.

## Edgewise coverage in the triangular-root branch

Under the absence of both preceding witnesses, apply Ducoffe–Dumitru's edgewise odd-cycle lemma in the tied counterexample to any edge in one copy of $`K`$. Its odd cycle stays within that copy of $`L`$. There are no triangles in $`K`$: one would use exactly one of its two marks by parity and would expand to a forbidden four-cycle. A cycle through both the gadget and $`K`$ has length at least five since $`xy`$ was removed in $`K`$. Thus the cycle in the edgewise lemma has length $`d+1`$ with $`d\in\mathcal D`$.

If the cycle stays in $`K`$, it uses exactly one mark and expands to length $`d+2`$ with only that port. Otherwise the gadget length $`g=3`$ requires $`\mu=0`$ or $`2`$. For zero markers expansion gives $`d`$, forbidden; two give $`d+2`$ through all three ports. With $`g=4`$, $`\mu=1`$ and expansion gives $`d`$, also forbidden. This proves the asserted coverage under the stated branch hypotheses. In particular applying the edgewise lemma to $`xs`$ shows that an all-three $`\mathcal D+2`$ cycle occurs in that branch.

## Audit and limit

The $`g=4,\mu=0`$ row is a real gap in the two-way comparison: it gives a single-port cycle of length $`2^k-2`$, which is not excluded by dyadic avoidance. The three-way result does not eliminate that row or the triangular-root tie. The edgewise coverage uses the tied minimum counterexample only when both other witnesses are absent. Prior art searched by root triangle, cut block, and replacement path lengths did not verify an identical test; no priority claim.
