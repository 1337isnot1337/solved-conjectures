# Interpolation across sizes for bipartite Turán numbers

**Open route for Erdős #713.** The [matching reduction](paired-vertices.md) leaves the existence of a leading coefficient open even for the mixed quadrilateral chain. The inequalities below record what sampling can and cannot supply.

Let $f(n)$ be the extremal edge count for any fixed forbidden graph with an edge, and put $g_\alpha(n)=f(n)/n^\alpha$. Induced sampling from an extremal $N$-vertex graph gives, for $2\le n\le N$,

```math
 g_\alpha(n)\ge g_\alpha(N)\left(\frac nN\right)^{2-\alpha}
 \frac{1-1/n}{1-1/N}.
```

Padding an extremal $n$-vertex graph gives $g_\alpha(N)\ge(n/N)^\alpha g_\alpha(n)$ if the forbidden graph has no isolated vertices. Isolated vertices in the forbidden graph can be stripped for sufficiently large host sizes: any copy of the nonisolated part extends using arbitrary unused vertices.

In particular, if $L=\limsup g_\alpha(n)$ is positive and finite and there are increasing near-optimal sizes $N_j$ with $g_\alpha(N_j)\to L$ and $N_{j+1}/N_j\to1$, sampling down from the next $N_j$ gives $\liminf g_\alpha(n)\ge L$. An algebraic lower construction valid on a relatively dense set of scales can supply this condition if it matches the limsup bound. Independent estimates of the form $c_1n^\alpha\le f(n)\le c_2n^\alpha$ leave it open.

Ordinary graph products cannot provide unrestricted size amplification. In the categorical product of two graphs, take a star with center $u$ in the first and a star with center $v$ in the second. The product vertices of the form $(u,y)$ for leaves $y$ of the second star are joined to all vertices $(x,v)$ for leaves $x$ of the first. In particular the product contains $K_{a,b}$ if the two stars have at least $a$ and $b$ leaves in the appropriate order. This forces any fixed bipartite forbidden graph once the stars have sufficient degree, even when the two factors are individually free of that graph. Replacing edges by complete bipartite blow-ups has the same obstruction.

For the [mixed-side chain](mixed-side-counterexample.md), a more specific amplification candidate is a construction with matched pairs and singleton vertices. It must preserve the fact that every quadrilateral has one matched pair opposite two singletons. Edges between pairs can be a matching with either choice of correspondence. A quadrilateral in the quotient may fail to have consistent representatives, so quotienting gives no unconditional quadrilateral-free property. A future construction needs either a rule resolving this consistency at new sizes or a bound showing that an already scalable subclass is asymptotically optimal.
