# The best gain can be a vanishing fraction of the target

Use the same definition of gain as Jandhyala in https://hexagonmath.org/pdf/2612.03499v1#page=6 and the fan construction with the following change. Instead of two copies of $F$, take $2b$ copies for a positive integer $b$. For each vertex of $F$, join its first $b$ copies to its last $b$ copies by all $b^2$ possible edges. Each of these connecting edges receives its own pair of colors appearing only at its endpoints. Include all those pairs in the lists of their respective endpoints. Keep the leaf edges and the two colors for each edge inside a copy unchanged.

Write $Q$ for the disjoint union of the copies before adding the connecting edges, and $N=|V(Q)|$. The base is triangle-free. A triangle using just connecting edges is impossible by bipartiteness. A triangle using two of them cannot use one edge of $Q$ since the two steps preserve the original vertex of $F$. A single connecting edge changes the copy and two edges of $Q$ cannot change it back.

The same full coloring works with one of the two private colors on each connecting edge, so $\tau=\nu$ as before. Each connecting edge is in $D$ for every maximum packing. Thus $|D|\ge bN/2$. At a center $x$ the private pairs are disjoint from one another and from all other colors. They do not affect the leaf argument or the conflict test on edges of $Q$. There is still at most one edge $s(x)$ of $Q$ whose $p$ color was not used on a leaf at $x$. Consequently $d_x\le b+3$, and $|D_{\rm leaf}|\le2N$.

For every $T$ with set of centers $W$, the gain is at most

```math
 2N+(b+4)|W|-|E(Q[W])|\le 2N+(b+4)^2\alpha(Q).
```

For the second inequality sample vertices of $W$ independently with probability $1/(b+4)$ and delete an endpoint of each surviving edge. Choose $F$ with independence ratio at most $b^{-3}$, which is possible by the same probabilistic argument. Dividing by $|D|$ gives

```math
 0\le \max_{\text{maximum packings}}\ \max_{T\subseteq V(B)}
 \frac{\sum_{x\in T}d_x-|E(B[T])|}{|D|}
 \le \frac4b+\frac{2(b+4)^2}{b^4}.
```

The lower bound uses $T=\varnothing$. The infimum of the best ratio is therefore zero, even with $\tau=\nu$ and $D$ nonempty for every maximum packing. All list sizes here are unrestricted.
