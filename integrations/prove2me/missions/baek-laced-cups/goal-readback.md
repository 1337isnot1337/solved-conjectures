## Baek laced-cups goal

`Prove2MeBaekLacing.interweaving` asserts the following for every natural $`n,k,N`$ and every coloring $`C`$.

Assume

- $`n\ge3`$, $`k\ge1`$, and $`N\ge\binom{n-1}{2}+k`$.
- There is no false chain of three steps, meaning four increasing vertices whose two consecutive triples are both false.
- There is no true chain of $`n-1`$ steps, meaning $`n`$ increasing vertices whose consecutive triples are all true.

Then there exist two strictly increasing sequences of length $`k`$ satisfying
```math
p_0<\cdots\lt p_{k-1}\le q_0<\cdots\lt q_{k-1},
```
such that every corresponding pair $`(p_i,q_i)`$ is laced at parameter $`n`$.

**Endpoints and vacuities.** The separation condition applies to every pair of indices, $`p_i\le q_j`$. Equality between the last left endpoint and the first right endpoint is permitted when compatible with lacing. Each corresponding pair nevertheless satisfies $`p_i<q_i`$, since $`n\ge3`$. The witnesses for different laced pairs need not be disjoint, distinct, or otherwise coordinated. There is no requirement that all cross-pairs be laced.

At $`n=3`$, the true-chain prohibition rules out every true increasing triple, and the false-chain prohibition consequently precludes $`N\ge4`$. Parameter choices admitting no coloring satisfying both prohibitions make the implication vacuous.

**Proof status.** The theorem ends in `by sorry`. No proof is supplied.
