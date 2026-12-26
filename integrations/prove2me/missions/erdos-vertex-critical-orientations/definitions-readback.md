## Erdős vertex-critical orientation definitions

- `Orientation G D` requires exactly one of $`D(u,v)`$ and $`D(v,u)`$ for each undirected edge of $`G`$, and neither for a nonedge. Loops are excluded.
- `Dicolorable D q` requires a map $`c:V\to\mathrm{Fin}(q)`$ such that no vertex reaches itself by a positive-length directed walk consisting entirely of arcs whose endpoints have equal colors. Equivalently, each color class induces an acyclic digraph. Colors need not all be used.
- `HasDichromaticNumber G k` means $`k`$ is the **least** natural $`q`$ for which every orientation of $`G`$ admits such a coloring. The coloring may depend on the orientation. For finite graphs this is the maximum, over orientations, of their individual dichromatic numbers.
- `VertexCritical G k` requires that $`G`$ have this exact number $`k`$, and that for every vertex $`v`$, the induced graph on all vertices other than $`v`$ have some exact number $`q<k`$. The smaller number may depend on $`v`$.
- `deletionCounts e k` consists of all natural $`r`$ for which there are a natural $`n`$ and simple graphs $`G,J`$ on the same vertex set $`\mathrm{Fin}(n)`$, with
  $`\displaystyle |E(G)|=e,\quad G\text{ vertex-critical at }k,\quad J\subseteq G,\quad \chi_{\mathrm{d}}(J)=k,\quad |E(J)|+r=e.`$
  Here $`\chi_{\mathrm d}`$ denotes the orientation-universal graph parameter defined above.

**Counts and vacuities.** Edges are undirected edges counted once. $`J`$ is a spanning subgraph, and isolated vertices are permitted. The count $`r`$ is the number of deleted edges, with $`0\le r\le e`$. Zero deletions are permitted. There is no criticality requirement on $`J`$, no requirement to preserve any particular orientation, and no fixed host graph across different witnesses. The set can be empty if no suitable $`G`$ exists.

The first four definitions permit arbitrary vertex types. Finiteness is imposed in `deletionCounts`. The empty graph on zero vertices admits a zero-coloring, whereas a nonempty vertex type cannot map to `Fin 0`. The vertex-deletion condition alone is vacuous on the empty vertex type.

**Proof status.** Definitions only. No theorem or proof is present.
