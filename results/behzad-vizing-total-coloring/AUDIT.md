# Verification and scope audit

Direct written self-audit only; no independent mathematical review, Lean verification, or priority claim.

For an independent side and a maximum-degree-two induced complement, a maximum-degree-saturating bipartite matching certificate reserves one odd-cycle edge per cycle. Under this certificate the total chromatic number is at most maximum degree plus two. The general conjecture remains open for unrestricted degrees.

Checks: Hall coverage of the full-degree vertices on both sides; alternating-path union of two matchings; the common missing colour and proper path/even/odd-cycle vertex lists; the dual transversal matroid rank certificate. See the [objection to a cancellation step](MURTHY-CANCELLATION-AUDIT.md) in arXiv:2003.09658v3. [Chen, Folz and Shan](https://arxiv.org/pdf/2612.22204v2#page=1) report the $`\Delta+2`$ bound for loopless multigraphs of multiplicity at most two when the maximum degree is sufficiently large. The certificate here has no large-degree hypothesis. Noel’s refutation is for the distinct list variant.

[Research source](https://github.com/1337isnot1337/solved-conjectures/blob/ebc1d00e78e6d92d43e6aaf89ba612b93c829e2b/research/behzad-vizing-odd-cycle-matching.md), exact blob 99b07551418a5e1088411bcae607162537f0fbde.

## Reserved edge palettes

Audit: disjoint crossing palettes, availability at nonisolated internal vertices, matching coverage of the full-degree side, a valid missing base vertex colour, and fractional-to-integral bipartite reserve routing. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d6036025afd0dae48d91dac976a3ceb7befad9f7/research/behzad-vizing-reserved-edge-palettes.md), blob 6bafa4ad6b14a3cf89c6a3752819ffbc44169a84. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Edge-only colour gluing

Audit: disjoint crossing palettes, availability at nonisolated internal vertices, matching coverage of the full-degree side, a valid missing base vertex colour, and fractional-to-integral bipartite reserve routing. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d379f03a3c3d66067a577954ac2739390d0344b1/research/behzad-vizing-edge-only-gluing.md), blob f6d582a25a487ce37d2225e2994cb8cf71ccfd9e. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Independently permuted palettes

Audit: uniform fixed-size samples, negative association on distinct colour coordinates, exact dependency graph, fixed reserve, and saturation of the crossing palette in the obstruction. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/76a4058bf11a5670d9354b7cb6c10f1091418dcf/research/behzad-vizing-permuted-palettes.md), blob 62d081ee965bfde2eb1c1b996cf35da234a2ebe6. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Typed clique crossing repairs

Audit: exact max-flow cut contributions by type, colour-disjoint matching shifts, invariant type colours, and the component-dependency Local Lemma. Chen–Fu–Ko already proved the ordinary bound on [split graphs](https://www.researchgate.net/publication/265985199_Total_chromatic_number_and_chromatic_index_of_split_graphs); this certificate allows multiple cliques, and concerns specified palette roles rather than the unqualified limit. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/ae2ed861991c782a3c9e85670a14e2417639cc22/research/behzad-vizing-typed-clique-crossings.md), blob 432fcaa315582838e4879dd6fee4cd36f4f2ae60. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Root-edge clique attachments

Audit: explicit strong clique colouring with mutually protected boundary vertex colours, exact attachment-multigraph reduction, and distinctions from split, rooted path, strongly and dually chordal families. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/b85bafdcab9050762090ef7edc1e3dcb466f7622/research/behzad-vizing-root-edge-clique-attachments.md), blob a0ac84b074388f359b3bcb5f746e96db068f6fa5. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Successive edge-attached clique palettes

Audit: inherited degree counts, local lists, alternating-path parity and exact boundary colour alignment. [Successive-clique theorem](SUCCESSIVE-CLIQUE-PALETTES.md) and [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/e1bcc5b7a3a052d6115c1567a804417b535c0588/research/behzad-vizing-successive-clique-palettes.md), blob 5bfc0886acee6c4be7be74d3d67ce355b5945369. Three explicit inherited-boundary tests extend the method to arbitrary-height edge-attached clique trees. Direct written self-audit only, no independent review or formalization.

## Coset-port Type 1 theorem

Audit: compatible group labels, exact complementary palettes at each port, and disjoint prefix/suffix intervals. The three-port counterexample only obstructs the fixed palette method. [Coset-port Type 1 theorem](COSET-PORT-LAMINAR-PALETTES.md) and [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/4ee9a253fe2eec9d7f173dbbd464f340b00e0a75/research/behzad-vizing-coset-port-laminar-palettes.md), blob 226269c7b64d1cdbaf81bd09b80dcafa5a7f3624. Two laminar families of subgroup cosets attain the Delta+1 bound under the stated odd clique attachments. Direct written self-audit only.

## Saturated core ports

Audit: the classical embedding is kept distinct from the new combined theorem; verify local port spectra, exact cross-edge capacities, and prefix/suffix palette allocation. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/248031ebf3e14b5a31b1fc41f9ddcbdfd047ad29/research/behzad-vizing-saturated-core-ports.md), blob c5bb086ed1c52f46983753a1f7367d56547ed967. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Even-port colour omissions

Audit: injectivity via perfect-factor completion, one-colour borrowing checks, and the tight-contact list-colouring reduction. [Even-port omission theorem](EVEN-PORT-COLOUR-OMISSIONS.md) and [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/cebfb4dc14689bad4fe17dc85992f71eec9d799b/research/behzad-vizing-even-port-colour-omissions.md), blob 3a7178f3b3ae2dd84f2df76892c7cb6edd40b3ae. Prescribed injections handle collisions at single and multiple tight contacts in a fixed Type 1 palette. Direct written self-audit only.

## Clique-hole crossing routes

Audit: integral slot flow, injective holes, odd-clique rainbow matching, fixed versus free labels, exact local edge-list sizes, and dependency graph. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/8d65f68da771520e71834d7b63aa9ba8f413b984/research/behzad-vizing-clique-hole-crossing-routes.md), blob d1b37338187393fbf9e3dde20cadda7fc66999ef. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Two-sided clique Hall theorem

Audit: row negative association, bounded column martingale conditional variance, two-axis Hall condition, and shared-clique dependencies. [Two-sided clique Hall theorem](TWO-SIDED-CLIQUE-HALL.md). Strong clique palettes via two-axis concentration give Type 1 in the stated asymmetric class. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/dc42896c3a9ea1a120abe74c18d6756b172b313f/research/behzad-vizing-two-sided-clique-hall.md), blob cea672041353d1772e6adbf645ee01d9f37305a3. Direct self-audit only.

## Logarithmic two-sided Hall

Audit: conditional full placement exposure, rectangular Hall test, independent-input comparison, read-h metric, exact method obstruction and classification of odd blocks. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/0bd3b191f17682eb0081717c8a729934f848c67a/research/behzad-vizing-logarithmic-two-sided-hall.md), blob 28d29ff2a80ef1f88e4ad85568429ee0760d6156. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.
