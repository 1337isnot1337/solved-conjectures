# An L² angular budget for the permanent swap-blocker network

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Tightens the [uniform-angle routing bound](swap-roots-and-diameter-routing.md) and gives a lower bound on the total number of blockers when the root set is small.

Use the hypotheses and notation of that note: $`X`$ is an exact optimizer at a strict jump with finite multiplicity and diameter $`D`$, $`\Lambda`$ is any unit triangular lattice pose, and the [Hall blocker graph](lattice-swap-poset.md) has $`d`$ unmatched roots. Every permanent off-lattice site reaches a root. Let $`L`$ be the maximum shortest path length to a root over permanent off-lattice original hull vertices, and let $`N`$ be the total number of permanent off-lattice sites (not just hull vertices). For sufficiently large $`D`$,
```math
         d\bigl(L/D +D^{-1/2}\bigr)\gg 1,\qquad
         N + d\sqrt D\gg D .
```
Thus, if $`d=o(\sqrt D)`$, the existence of long chains is unavoidable: $`L=\Omega(D/d)`$, and the entire permanent blocker network has at least $`\Omega(D)`$ vertices. In particular a sublinear-size permanent network requires $`\Omega(\sqrt D)`$ unmatched roots. Previously the uniform angular bound required $`d=o(D^{1/3})`$ for the long-chain conclusion.

## Normal angles can be trimmed on a set of small measure

As before, the maximum inside-lattice swap produces an exact optimizer $`X_*`$. By finite multiplicity every vertex of its hull $`K_*`$ is a diameter endpoint and therefore an original, permanent hull vertex. Choose the support-function origin for $`K_*`$. We use the [support and turn estimates](quarter-power-induced-diameter-matching.md):
```math
  \int_0^{2\pi}|h'(\theta)|^2\,d\theta\ll D,\qquad
               \sum_v\alpha_v^3\ll 1/D ,
```
where the sum is over its hull vertices and $`\alpha_v`$ is the length of the outward normal cone. In this origin the inscribed radius is $`\gg D`$.

Set $`\tau=A/\sqrt D`$ for a large fixed absolute $`A`$. Exclude normal angles $`\theta`$ with $`|h'(\theta)|>D\tau`$, and the whole normal cones of any vertices with $`\alpha_v>\tau`$. The excluded angular measure is $`O(1/(D\tau^2))=O(1/A^2)`$, by Chebyshev's inequality and $`\sum_{\alpha_v>\tau}\alpha_v\le \tau^{-2}\sum\alpha_v^3`$. Ignore the finitely many normals to edges. For each other $`\theta`$, let $`v`$ be the supporting vertex, choose any diameter $`vw`$ incident to it, and put $`u=(v-w)/D`$. Its angle is in the normal cone of $`v`$, hence within $`\tau`$ of $`\theta`$. At angle $`\theta`$ the tangential component of $`v`$ equals $`h'(\theta)`$, so the radial ray of $`v`$ is within $`O(\tau)`$ of $`\theta`$. The components of $`v`$ and $`w`$ perpendicular to $`u`$ agree, since $`v-w=Du`$; they have absolute value $`O(D\tau)`$, by the bound at $`\theta`$ and $`|v|=O(D)`$. Further, $`(-u)\cdot w=h(\arg(-u))\gg D`$, since $`-u`$ supports $`K_*`$ at $`w`$. Thus the radial ray of $`w`$ is within $`O(\tau)`$ of $`\theta+\pi`$.

There are just $`O_\epsilon(D^\epsilon)`$ diameters with both endpoints in $`\Lambda`$, from exact triangular lattice norm arithmetic and the nonrepetition of an oriented diameter displacement as in the preceding note. If a chosen diameter has both endpoints in $`\Lambda`$, its surviving normal cone at the supporting vertex has length at most $`\tau`$. All such cones have total measure $`O_\epsilon(D^\epsilon\tau)=o(1)`$. Choose $`A`$ to make the first excluded angular measure at most $`\pi/2`$, and then take $`D`$ large. We have proved that a set of normal angles of measure at least $`\pi`$ is covered by the $`O(D^{-1/2})`$-neighborhoods of the radial rays of permanent off-lattice vertices of $`K_*`$ and of their antipodes.

## Bounds from the roots and from the whole network

For the first estimate, if $`L\gg D`$ there is nothing to prove. Otherwise, by taking the threshold for that trivial case a sufficiently small absolute multiple of $`D`$, any root within Euclidean distance $`2L`$ of a hull vertex has radial norm $`\gg D`$. Every permanent off-lattice hull vertex is within Euclidean distance $`2L`$ of its chosen root, since every arc connects two sites blocking the same hole and has length $`<2`$. Its radial ray and that of the root differ by $`O(L/D)`$. The angular covering proved above is therefore covered by at most $`2d`$ arcs of radius $`O(L/D+D^{-1/2})`$, proving the first inequality.

For the total network bound, take the underlying undirected graph induced by permanent off-lattice sites alone. In a directed path from any such site to a root, every intermediate vertex is permanent because it also reaches a root. Each undirected component therefore contains an unmatched root; there are at most $`d`$ components. If any component has at least $`cD`$ sites for a small fixed $`c>0`$, then $`N\gg D`$. Otherwise in each component with $`s`$ sites that contains a hull vertex of $`K_*`$, choose that vertex as reference. All its sites are within distance $`2(s-1)`$ of the reference, by a simple path in the undirected graph. For $`c`$ small enough, all their radial norms are $`\gg D`$, and their radial rays are in one arc of radius $`O(s/D)`$. The normal angle covering above now fits in arcs of total length $`O(N/D+dD^{-1/2})`$, counting the antipodal arcs and the $`O(D^{-1/2})`$ expansion once per component. The covered measure is at least $`\pi`$, yielding the second inequality.

This strengthens the necessary conditions for a narrow lattice-defect network. It leaves open whether networks of linear or greater size can support finite, bounded multiplicity, and it does not resolve the conjecture.
