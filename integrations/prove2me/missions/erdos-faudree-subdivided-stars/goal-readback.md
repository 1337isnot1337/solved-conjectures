# A907 · Second blind reconstruction

## Statement of `Prove2MeErdosFaudreeSubdividedStars.size_ramsey_minimum`

For every natural number d and every natural number t, assume 3 ≤ d and 1 ≤ t. For this same pair d, t, the following two assertions both hold.

1. There exists a natural number n and there exists a simple graph F on the n labels 0 through n − 1 such that F has the colouring property below for d, t and the number of edges of this very F equals (d + 1) · t.
2. For every vertex type V in an arbitrary universe and every simple graph F on V, if V is finite and if F has the colouring property below for d, t, then (d + 1) · t is at most the number of edges of F.

The colouring property quantifies over every simple graph R on the same vertex type as F. If every edge of R is in F, then at least one of the following alternatives holds for that R.

* There exist t pairs of vertices (aᵢ, bᵢ), indexed by 0 ≤ i < t, with all 2t vertices distinct, such that for every i the edge aᵢ bᵢ belongs to R.
* There exist d + 2 pairwise distinct vertices c, z and xᵢ for 0 ≤ i < d such that for every i the edge c xᵢ belongs to F and is absent from R, and for some j with 0 ≤ j < d the edge xⱼ z belongs to F and is absent from R.

Here i and j are natural indices. Taking R red gives all remaining edges of F the colour blue. Thus the first alternative selects a red matching of size t. The second selects a blue star with d spokes and one edge subdivided once, with c its centre and xⱼ the subdivision vertex. The choices may depend on the colouring. Both alternatives may hold, extra edges are allowed, and there is no requirement that both colours occur.

The count is the natural cardinality of the edge set, counting each unordered edge once. The first assertion permits n and F to depend on d and t and requires one host graph to work for every colouring. The second assertion quantifies afresh over V and F, independently of the witnesses in the first. It assumes finiteness of the vertex type and requires no particular enumeration. There is no prescribed order of the host, connectivity assumption or relation between d and t beyond the two stated inequalities. Taken together, the assertions specify the attained minimum number of edges among finite simple graphs with the property.
