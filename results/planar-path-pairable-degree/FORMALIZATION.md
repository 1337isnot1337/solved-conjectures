# Lean formalization scope: four-vertex routing fact only

This file records a **partial** formalization. It covers one self-contained component
theorem, the "four-vertex fact" of Section 3 of the [README](README.md). It does **not**
formalize the headline result: the asymptotic $`\Delta_{\min}^p(n)=4n/9+O(1)`$, the
$n/2+3$ four-hub bound, the lower bounds, the finite price certificate or the
half-integral routing result are all **not formalized**, and no planarity or
path-pairable graph notion appears in the Lean files.

## Formalized

The theorem `PlanarPathPairableFourRouting.four_vertex_routing`, in
[`lean/Conjectures/PlanarPathPairableRoutingMain.lean`](../../lean/Conjectures/PlanarPathPairableRoutingMain.lean).
Supply `S` and demand `D` are symmetric, zero-diagonal multiplicity matrices on
`Fin 4` (loopless multigraphs on four vertices). Assume that for every cut `X` the
demand weight across `X` is at most the supply weight across `X`, and that every vertex
has even combined supply-plus-demand degree. Then there is a finite list of simple
paths (no repeated vertex, at least two vertices) such that, for each pair `a < b`,
exactly `D a b` paths join `a` and `b`, and each edge `{u, v}` is used by the paths
at most `S u v` times in total.

This is the statement proved in Section 3 of the README (integral routing on four hubs),
with the paths taken simple, which is the form obtained after erasing cycles.

The Lean proof is not the README's case analysis. It inducts on the total demand: a
one-step lemma (`coreStep`, proved by `omega`) shows that, when a demand `ab` is
positive, one of the five paths `ab`, `acb`, `adb`, `acdb`, `adcb` can be removed from
supply and demand while preserving the cut and parity conditions. This one-step lemma
is a new argument, not a transcription of the README proof.

## Not formalized

- The headline theorem and every statement about maximum degree of path-pairable planar graphs.
- The four-hub graph construction and the $n/2+3$ (or $n/2+1$) upper bound,
  including the probabilistic choice of assignments and the variance argument of Section 2.
- The reduction of a pairing on the four-hub graph to a demand/supply instance (Section 1);
  the Lean theorem is only the final routing step, stated on abstract multigraphs.
- The lower bound, structure theorem, square-metric argument and five-hub constructions.
- The half-integral routing result and its finite computation.
- Planarity of any graph.

## Checks

Built with `lake build Conjectures.PlanarPathPairableRoutingMain` on the pinned
toolchain; the files compile with `-DwarningAsError=true`. `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`. A keyword grep for placeholders, native computation, new axioms and unchecked-code escapes finds nothing in the Lean files. The modules are `PlanarPathPairableRoutingCore`,
`...Defs`, `...StepsA`, `...StepsB` and `...Main`; the root imports were not edited.
