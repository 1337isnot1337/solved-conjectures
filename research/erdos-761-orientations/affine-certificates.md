# How many parity conditions can force a hard orientation?

**Partial result for Erdős 761.** Fix an original graph $G$ and an integer $q\ge1$. Let $a$ be the smallest order of an induced subgraph admitting an orientation of dichromatic number greater than $q$. Set $a=\infty$ if none exists. **Every consistent system of fewer than $a-1$ independent binary linear equations on the original edge directions has a solution admitting $q$ acyclic colours.** The checks may use arbitrary sets of edges.

Write the system as $Ax=b$ with rank $r$. Take $r$ linearly independent columns, corresponding to pivot edges. Partition the vertices into the connected components formed by the pivot edges, including isolated vertices. Each block has at most $r+1$ vertices. Order the blocks arbitrarily and direct every crossing edge forward. Give arbitrary directions to the remaining nonpivot edges inside the blocks. The pivot columns are a basis of the column space, so there is a unique choice of their bits completing the system. Every directed cycle is confined to one block. Each block has order less than $a$ and so can be coloured using the same palette of $q$ hues. This proves the assertion.

In fact a consistent affine system which forces more than $q$ colours has the following property for **every** column basis. At least one component of its pivot edges induces a host on which some orientation requires more than $q$ colours. The same conclusion holds for every accepting transcript of an adaptive decision tree using parity questions, if acceptance certifies the given orientation needs more than $q$ hues. A nonempty transcript is itself a consistent affine system. For $q=1$ the minimum rank is exactly $g-1$ on every host of finite girth $g$. Here $a=g$, and $g-1$ equations force a shortest cycle to be directed by requiring all of its edge directions to agree relative to one traversal.

## The high-girth cost is exponential even on positive instances

If the girth is at least $g$ and $a$ is finite then
```math
a\ge (2q-1)^{\lfloor(g-1)/2\rfloor}.
```
Take a smallest witness and fix a hard orientation of it. Every vertex has at least $q$ in-neighbours and $q$ out-neighbours, since otherwise one of the $q$ hues used after deleting it would be absent on one side and could extend. Its underlying minimum degree is at least $2q$. Counting nonreturning walks to depth $\lfloor(g-1)/2\rfloor$ gives the displayed Moore bound. For $q=1$ use also the immediate bound $a\ge g$.

For fixed $q\ge2$ the minimum possible rank of an affine certificate on a girth-at-least-$`g`$ host, allowing the host to vary, is therefore $\exp(\Theta_q(g))$. For the upper bound, the [high-girth blow-up construction](high-girth-precolouring.md) gives a graph on $\exp(O_q(g))$ vertices with a verified existence proof of a hard orientation. Fixing all its edge directions uses at most the square of that many equations. The lower bound applies to every original host and every consistent affine certificate on it.

One can also impose a rank limit specifically on **cycle parities** in the [quadrilateral test criterion](quadrilateral-tests.md). Let $W$ be the sum of the virtual quadrilateral spaces, embedded on the original edge set, and let $C$ be the binary cycle space of the original host. Suppose $q\ge2$, put $k=\lfloor q/2\rfloor$, and use $a_k$ for the minimum witness order at $k$ hues. If $\dim(W\cap C)<a_k-1$, no orientation can make every surviving-family test robust at $q$.

Indeed, for any proposed orientation $x$, solve for a $k$-dicolourable orientation $y$ having the same parities on $W\cap C$, by the first assertion. There is a vertex push of $y$ agreeing with $x$ on all of $W$. To see this, the restrictions of the original cut space $C^\perp$ to $W$ are exactly the functionals vanishing on $W\cap C$. The push of $y$ admits $2k$ hues by subdividing its original hues according to the switch bit. Some test of that push admits $2k$ hues by colouring survival. Its quadrilateral parities are the same as the corresponding test of $x$, so that test of $x$ has a push admitting at most $2k\le q$ hues. Total reversal does not change the count.

Thus no matter how many tests or virtual quadrilaterals one uses, for $q\ge4$ a successful robust certificate at large girth must see exponentially many independent **real cycle parities** in their combined linear span. At $q=2,3$ it must see at least $g-1$. This restricts this proof method and does not establish a chromatic threshold for the conjecture.
