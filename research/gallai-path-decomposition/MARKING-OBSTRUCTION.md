# A marking obstruction for the shared-terminal LP

The obvious induction would add one marked vertex at a time and charge at most half a path per copy:
```math
\lambda(H,S)\stackrel{?}{\le}\lambda(H,S\cup\{v\})+1/2.
```
It is false even on a connected unicyclic graph. This obstruction is to the induction rule, **not** to [Gallai's conjecture](README.md).

Take the triangle $`a,b,c`$ and attach the two-edge pendant path $`a-u-z`$. For $`S=\{u\}`$, the shared-terminal rate is $`c_H(\{u\})/2`$ by the [single-root wedge formula](PENDANT-PROBES.md#uncapped-budget-and-repetition). The exterior cost is exactly four. It is at most four by taking the paths $`z-u-a-b-c`$ and $`a-c`$. It is at least two because $`a,z`$ are odd. If it were two, the root degree two and endpoint parity allow either zero or two root endpoints. With zero root endpoints, the partition has one path, impossible on a triangle. With two root endpoints it has two paths, one of which is the single edge $`u-z`$, since $`z`$ has degree one. The other would have to cover the triangle and $`ua`$, again impossible. Exterior cost is even, so it is four.

Now mark $`b`$ as well. There is one ray $`u-z`$, one transit $`u-a-b`$, and one ray $`b-c-a`$. They partition the edges. The three pieces fit a single shared-terminal pattern. They need not form one simple path in the original copy because the two occurrences of $`a`$ belong to different pieces. The [cyclic template lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) places the pieces in different copies, so the rate is at most one. The odd private vertices $`a,z`$ give rate at least one. Hence the exact rates are two and one, a drop of one rather than at most one-half.

In this example the two-mark rate has one-half unit of slack relative to the conjectural bound. The lost half-unit is precisely the slack an induction would need to preserve when the vertex is unmarked. A valid induction must account for the way two pieces touching the same private vertex can coexist in a fractional pattern after that vertex is separated across copies.
