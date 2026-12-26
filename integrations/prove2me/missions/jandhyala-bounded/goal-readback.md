### B. Bounded counterexample

There exist natural numbers $`n,k`$, a triangle-free simple graph $`H`$, and lists of size at most 46 at every vertex, admitting a maximum packing, such that **for every maximum packing $`j`$** and every $`T\subseteq\{x:d_j(x)>0\}`$,

```math
\sum_{x\in T}d_j(x)<|E(S_j)|+|E(C_j[T])|.
```

The palette size and graph order are unrestricted. The same host and lists must defeat every maximum packing, including those with different colored supports.

The empty set is eligible, forcing $`|E(S_j)|>0`$. Taking all positive-degree vertices forces $`|E(C_j)|>|E(S_j)|`$ for every maximum packing.

**Proof status:** Unproved. Line 14 ends in `by sorry`.
