# Tight cuts obstruct one-pair toughness-preserving suppression

14 December 2026. Research for [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). This is an obstruction to an attempted reduction, not a non-Hamiltonian tough graph, a refutation of Chvátal’s conjecture, or a claim about classical edge-connectivity splitting-off. Direct written self-audit; no independent review or priority claim.

## Full cut criterion at an integer threshold

Let q be a positive integer, let G be q-tough, and delete a vertex v. Let F be any set of edges to add on the survivors. Then (G-v)+F is q-tough if and only if every tight cut T of G containing v, with |T|=q c(G-T) and c(G-T) at least two, has an added edge whose endpoints are in distinct components of G-T.

Indeed a deficient residual cut X in G-v leaves c≥2 components, and by applying toughness of G to X with v added, |X|+1≥q c. Integrality forces |X|=q c−1. Thus precisely these deficient cuts correspond to tight T=X union {v}. One crossing edge joins two components, and c-1 components are affordable because |X|≥q(c-1). Without one, exactly the same deficient cut persists. Adding edges cannot create a new deficient cut. In particular, if G is strictly more than q-tough then deleting any one vertex already leaves a q-tough graph. Under equality, finding a single admissible pair is an intersection of crossing-pair requirements, not a guarantee from toughness.

Every member of a tight cut has neighbors in at least two of its surviving components: putting it back otherwise leaves at least as many components with fewer deleted vertices. Also each individual component H of G-T satisfies |U|≥q(c(H-U)-1) whenever H-U is nonempty. Apply toughness to T union U, for which the other components survive intact. Thus compact receivers in a tight separator are internally robust in this precise sense; this does not imply their Hamilton-connectedness.

## Arbitrarily high exact repair cost

Take the complete (q+1)-partite graph G on equal parts of size m≥2, for q≥2. A cut leaving at least two components must leave vertices only in one part (otherwise the remaining complete multipartite graph is connected). Retaining a full part minimizes the ratio, so G has toughness exactly q. It is Hamiltonian by cycling through the parts in order repeatedly.

For any v, its own part loses one vertex while q intact parts remain. For each intact part B, deleting the complement of B in G−v leaves m components with deletion cost qm−1. Thus every toughness-preserving repair must put at least one edge inside every intact part. In particular, adding fewer than q edges cannot improve the toughness at all: it remains q−1/m. Conversely, adding one ordinary edge inside each intact part is enough. Any originally deficient cut left a full intact part, each such part is now repaired, and all other cuts were already valid. The added edges may be chosen disjoint, with both endpoints in N(v).

Thus even on Hamiltonian graphs of unbounded toughness, deleting a vertex and adding one virtual path edge between its neighbors never preserves the toughness threshold on this family. A bounded number of repairs independent of q also cannot preserve it. This blocks a naive induction based on a single reversible edge replacement; it neither rules out more flexible reductions nor proves non-Hamiltonicity of any graph.

## Scope and provenance

[Chvátal (1973)](https://doi.org/10.1016/0012-365X(73)90138-6) supplies the toughness definition and the multipartite comparison. [Cai and Mader’s constrained splitting-off work](https://doi.org/10.1137/S0895480199364483) preserves edge-connectivity, a different condition; [Hoàng–Robin’s tough closure](https://www.sciencedirect.com/science/article/pii/S0012365X24000037) adds degree-controlled edges without this vertex deletion. Exact searches on toughness-preserving suppression, deleting vertices and adding local pairing edges, and complete multipartite examples located no identical statement of the cut-hitting criterion. The facts about complete multipartite toughness are classical, and absence of prior priority evidence is not priority. No finite search is used as a premise.
