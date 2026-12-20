# Lean formalization of the even double-torus counterexample

The [Lean source](../../lean/Conjectures/GrunbaumEvenDoubleTorus.lean) formalizes the headline existence theorem of the [landing page](README.md). The final statement is `GrunbaumEvenDoubleTorus.exists_even_double_torus_triangulation_without_grunbaum_coloring`. It says that some combinatorial oriented map is an even triangulation with Euler characteristic $-2$ whose triangles have three distinct corners. The map is loopless and has a nonseparating digon, and it admits no Grünbaum coloring. Representativity is not defined in Lean; the statement uses looplessness and the nonseparating digon directly, and their topological reading is explained below. The proof uses the seven oriented cycles from the landing page and is kernel-checked. It uses no `sorry`, custom axiom or `native_decide`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Lean excerpt**

```lean
theorem exists_even_double_torus_triangulation_without_grunbaum_coloring :
    ∃ (n : ℕ) (M : OrientedMap (Fin n)),
      M.IsTriangulation ∧ M.HasDistinctCorners ∧ M.IsEven ∧ M.eulerChar = -2 ∧
        M.Loopless ∧ M.HasNonseparatingDigon ∧ ¬ M.HasGrunbaumColoring
```

## What the definitions model

- `OrientedMap D` is a rotation system on a finite set of darts. It consists of a vertex rotation $\sigma$ and a fixed-point-free involution $\alpha$ that pairs the two darts of each edge. The group they generate must act transitively, so the map is connected. The face permutation is $\varphi=\sigma\alpha$. Gluing the faces of such a map gives a closed connected orientable surface, so orientability is built in. Parallel edges are allowed.
- `numVertices`, `numEdges` and `numFaces` are the numbers of cycles of $\sigma$, $\alpha$ and $\varphi$. Each is the cardinality of the quotient by Mathlib's `Equiv.Perm.SameCycle`. `eulerChar` is $V-E+F$. For an orientable surface of genus $g$ this equals $2-2g$, so the value $-2$ means the double torus. The relation $\chi=2-2g$ itself is not formalized.
- `IsTriangulation` says that every cycle of $\varphi$ has length 3, measured by Mathlib's `Function.minimalPeriod`. `HasDistinctCorners` says that the corners at the darts $d$, $\varphi d$ and $\varphi^2 d$ of every triangle are three different vertices; with `IsTriangulation` this also makes the three sides of each face distinct edges. `IsEven` says that every cycle of $\sigma$, which is a vertex degree, has even length.
- `Loopless` says that the two darts of an edge never lie in the same cycle of $\sigma$. The theorem states `Loopless` itself. Representativity is not defined in Lean. Topologically, a closed curve that meets the map in a single point stays inside one face apart from that point. When every triangle has three distinct corners and three distinct sides, as here, such a curve bounds a disk, so it is not essential and the representativity is at least two. This elementary implication is not formalized.
- `IsDigon d₁ d₂` says that two darts from different edges start at the same vertex and end at the same vertex. `Nonseparating d₁ d₂` says that the dual graph stays connected when these two edges cannot be crossed: every dart reaches every other by facial steps $\varphi$ and by $\alpha$-steps across the remaining edges. A nonseparating simple closed curve is essential, so the digon shows that the representativity is at most two, hence exactly two together with looplessness. The Lean statement proves only `HasNonseparatingDigon`; the topological facts that nonseparating curves are essential and that the curve through the digon meets the map in two points are not formalized.
- `IsGrunbaumColoring c` takes `c : D → Fin 3`, constant on each edge ($c(\alpha d)=c(d)$). Every face must see all three colors: for each dart $d$ and color $k$ some $j$ has $c(\varphi^j d)=k$.

## The explicit map and its checks

The darts are the 54 directed edges of the cubic dual from the landing page, numbered face by face. The rotation $\sigma$ of the triangulation `T` is the facial successor of the cubic map. Small kernel `decide +kernel` computations over lookup tables prove the following theorems, through general lemmas proved in the file.

- `T_counts` gives 7 vertices, 27 edges and 18 faces. `T_eulerChar` gives $7-27+18=-2$.
- `T_isTriangulation` proves that all faces are triangles. `T_degree` and `T_isEven` give the degrees 10, 8, 10, 8, 6, 6, 6.
- `T_loopless` proves looplessness. `T_triangle_corners_distinct : T.HasDistinctCorners` proves that every triangle has three distinct corners.
- `T_isDigon` and `T_nonseparating` treat the digon made of the duals of the cubic edges 0–4 and 1–5. Connectivity of the map and of the cut dual graph uses breadth-first parent tables, which are checked by strong induction on depth.
- `T_no_grunbaum_coloring` first shows that every coloring of a triangular face that uses all three colors is a rainbow. It then reduces a Grünbaum coloring of `T` to a proper 3-edge-coloring of the 27 edges of the cubic dual. `no_tait_nested` refutes that by an exhaustive kernel search. Its 54 hypotheses are the pairs of edges that meet at a cubic vertex. Each hypothesis is tested as soon as both of its edges are colored, so the search tree has only 2476 nodes.

The non-colorability proof is computational. It does not formalize the Petersen-graph argument or the count of 19 perfect matchings given on the landing page.

## Not formalized

- The minimality of 18 triangles and the uniqueness of the example up to map isomorphism. These use the weak-snark enumeration of Brinkmann, Goedgebeur, Hägglund and Markström and the map enumeration in [MAPS.md](MAPS.md).
- The other rows of the surface table in [MINIMA.md](MINIMA.md).
- The topological facts used to interpret the combinatorial statement. These are the classification of surfaces, $\chi=2-2g$, the implication from looplessness to representativity at least two, the essentiality of nonseparating curves, and hence the statement that the representativity equals two.

Build the module with `lake build Conjectures.GrunbaumEvenDoubleTorus` from `lean/`. It compiles in about ten seconds.
