# Three-face components in the six-hexagon residual

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Scoped zero-deletion, simple planar, marked-free six-short conformal branch only. Direct self-audit; no independent review, priority claim or conjecture resolution.

Use [the six-hexagon residual](SIX-SINGLETONS-SIX-SHORT-PLANAR-SIX-HEXAGON-RESIDUAL.md). In its marked-face multigraph, a three-face component consists of three compressed hexagons; face i contains the marks at its two seams with its cyclic neighbors. Those marks each occur in exactly two long faces, and their long sectors are consecutive, so the two corresponding hexagons share an edge at that interleaver. The seam's ordinary other endpoint and the opposite local orientations fix the two endpoint identifications. Since each pair of the three faces already shares its seam, no additional ordinary vertex identification across those faces is possible (proper facial intersection). Any interleaver of the other component is absent from the three long faces and cannot occur on a short square forced at one of these roots, since a short switched face has only one switch and all six marks interleave.

The [polygon replay](verify_six_short_planar_hex_triangle.js) fixes cyclic order of the three hexagons and covers the two mark color types (all alike or two alike). On each hexagon one mark is at position zero; the second is at 2 or 4 if of like color or 3 if of opposite color. Adjacent marks would create an exposed edge that switches twice on both sides, making it a shared seam instead. At each seam both choices of preceding/following edge are tried, with the opposite direction in the neighboring hexagon. After the gluing only simple facial cycles, proper intersections and legal degrees are accepted. This produces 28 same-color and 12 mixed-color oriented records. At a marked root the shared spoke has one phase and the two exterior spokes the other.

The [extension replay](verify_six_short_planar_hex_triangle_extension.js) checks exact physical cycles and grows the short squares forced at the three live roots, reusing any allowed ordinary vertex or adding a fresh one, while retaining cyclic rotation and proper facial intersections. It excludes all 40 records with no capped or omitted case. Run:
```sh
node verify_six_short_planar_hex_triangle.js > layouts.jsonl
node verify_six_short_planar_hex_triangle_extension.js layouts.jsonl
```

Thus the only remaining six-hexagon component type in this route has a single six-face component. This does not close positive-deletion cases or the conjecture.
