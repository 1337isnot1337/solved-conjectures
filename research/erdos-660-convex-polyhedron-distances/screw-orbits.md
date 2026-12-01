# A linear distance count alone does not force a large circle

The [large-circle proof](large-circle.md) uses the specific deficit below $n/2$ to derive constraints. A weaker assumption of $O(n)$ distances cannot force a large concyclic subset, even with every point a vertex.

Fix integers $k\ge2$, $m\ge3$ and a real $\alpha$ with $\alpha/(2\pi)$ irrational. Take $m$ equally spaced points on the cylinder of radius one at each of the heights $3j$, for $0\le j\lt k$. Rotate the polygon at height $3j$ by angle $j\alpha$. All $km$ angles are distinct modulo a full turn. The horizontal linear functional in the direction of any one vertex attains its unique maximum at that vertex, so every point is exposed. The set spans three-space.

For a height difference $3t$ with $1\le t\lt k$, the complete squared-distance list is
```math
9t^2+2-2\cos(t\alpha+2\pi a/m),\qquad 0\le a\lt m.
```
All $m$ values differ. Equality of two cosines requires equality of the arguments modulo $2\pi$ or equality of one with the negative of the other modulo $2\pi$. The former fixes $a$, and the latter is excluded by the irrationality of $\alpha/(2\pi)$. The intervals $[9t^2,9t^2+4]$ for different $t\ge0$ are disjoint. For $t=0$ there are $\lfloor m/2\rfloor$ positive chord lengths. Thus the total positive distance count is $(k-1)m+\lfloor m/2\rfloor$.

A horizontal plane contains at most one layer, and any nonhorizontal plane intersects the circle of each layer in at most two points. Consequently every circle contains at most $\max(m,2k)$ vertices. Taking $k=m$ yields $n=m^2$ vertices, $n-O(\sqrt n)$ distances, and at most $2\sqrt n$ points on any circle. The example gives no deficit below the target. It shows why an inverse argument that extracts a circle of size asymptotically larger than $\sqrt n$ must use more than the assumption $D(P)=O(n)$.
