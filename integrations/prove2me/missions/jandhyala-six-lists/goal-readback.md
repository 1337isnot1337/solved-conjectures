### C. Six lists or five shared edges

For every finite triangle-free $`H`$, every list assignment, and every maximum packing $`j`$, assume that **each vertex separately** satisfies

```math
|L(x)|\le6
\quad\text{or}\quad
|\{y:j(x,y)\ne\mathrm{none},\ |L(x)\cap L(y)|\ge2\}|\le5.
```

Then there exists a maximum packing $`j'`$ with exactly the same colored support as $`j`$, and some $`T\subseteq\{x:d_{j'}(x)>0\}`$, satisfying

```math
|E(S_{j'})|+|E(C_{j'}[T])|
\le\sum_{x\in T}d_{j'}(x).
```

The five-edge condition counts colored neighbors sharing at least two **list colors**, irrespective of whether those colors are missing. The two alternatives can vary from vertex to vertex. All conclusion quantities are recomputed after recoloring. The empty set is permitted.

**Proof status:** Unproved. Line 17 ends in `by sorry`.
