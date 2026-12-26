## Definitions

The first four predicates take arbitrary vertex types, including infinite ones.

- **`Orientation G D`** requires every pair to be adjacent exactly when one of the two possible directed arcs occurs, and prohibits both arcs together. This excludes loops and extra arcs.
- **`Dicolorable D q`** requires some map into `Fin q` such that no vertex has a positive-length return walk along arcs whose endpoints have equal colors. Equivalently, every color class is acyclic. Unused colors are permitted. Zero colors work exactly for the empty vertex type. The relation itself is unrestricted here.
- **`HasDichromaticNumber G k`** makes $`k`$ the least natural number $`q`$ for which every orientation admits such a coloring. The coloring may depend on the orientation. This is a graph parameter. Existence of a finite least $`q`$ is part of the condition.
- **`VertexCritical G k`** requires the exact number $`k`$ and, for each vertex, an exact strictly smaller natural number for the graph induced on all other vertices. This smaller number may depend on the vertex. No common orientation is specified.
- **`deletionCounts e k`** is the set of natural numbers $`r`$ for which some natural $`n`$ and simple graphs $`G,J`$ on the same `Fin n` satisfy all of the following. $`G`$ is vertex-critical at $`k`$, has exactly $`e`$ edges, $`J`$ is a spanning subgraph of $`G`$ with exact number $`k`$, and $`|E(J)|+r=e`$.

The last set includes zero whenever such a host exists, never contains $`r>e`$, and can be empty. Inclusion is weak, $`n`$ is free, and $`J`$ has no separately stated criticality requirement.
