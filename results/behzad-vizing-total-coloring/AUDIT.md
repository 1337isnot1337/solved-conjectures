# Verification and scope audit

Direct written self-audit only; no independent mathematical review, Lean verification, or priority claim.

For an independent side and a maximum-degree-two induced complement, a maximum-degree-saturating bipartite matching certificate reserves one odd-cycle edge per cycle. Under this certificate the total chromatic number is at most maximum degree plus two. Ordinary Total Colouring remains open.

Checks: Hall coverage of the full-degree vertices on both sides; alternating-path union of two matchings; the common missing colour and proper path/even/odd-cycle vertex lists; the dual transversal matroid rank certificate. The original preprint claim arXiv:2003.09658v3 is not treated as verified; late-2026 primary papers still describe ordinary TCC as open. Noel’s refutation is for the distinct list variant.

[Research source](https://github.com/1337isnot1337/solved-conjectures/blob/ebc1d00e78e6d92d43e6aaf89ba612b93c829e2b/research/behzad-vizing-odd-cycle-matching.md), exact blob 99b07551418a5e1088411bcae607162537f0fbde.

## Reserved edge palettes

Audit: disjoint crossing palettes, availability at nonisolated internal vertices, matching coverage of the full-degree side, a valid missing base vertex colour, and fractional-to-integral bipartite reserve routing. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d6036025afd0dae48d91dac976a3ceb7befad9f7/research/behzad-vizing-reserved-edge-palettes.md), blob 6bafa4ad6b14a3cf89c6a3752819ffbc44169a84. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Edge-only colour gluing

Audit: disjoint crossing palettes, availability at nonisolated internal vertices, matching coverage of the full-degree side, a valid missing base vertex colour, and fractional-to-integral bipartite reserve routing. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d379f03a3c3d66067a577954ac2739390d0344b1/research/behzad-vizing-edge-only-gluing.md), blob f6d582a25a487ce37d2225e2994cb8cf71ccfd9e. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Independently permuted palettes

Audit: uniform fixed-size samples, negative association on distinct colour coordinates, exact dependency graph, fixed reserve, and saturation of the crossing palette in the obstruction. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/76a4058bf11a5670d9354b7cb6c10f1091418dcf/research/behzad-vizing-permuted-palettes.md), blob 62d081ee965bfde2eb1c1b996cf35da234a2ebe6. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Typed clique crossing repairs

Audit: exact max-flow cut contributions by type, colour-disjoint matching shifts, invariant type colours, and the component-dependency Local Lemma. Chen–Fu–Ko already proved the ordinary bound on [split graphs](https://www.researchgate.net/publication/265985199_Total_chromatic_number_and_chromatic_index_of_split_graphs); this certificate allows multiple cliques, and concerns specified palette roles rather than the unqualified limit. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/ae2ed861991c782a3c9e85670a14e2417639cc22/research/behzad-vizing-typed-clique-crossings.md), blob 432fcaa315582838e4879dd6fee4cd36f4f2ae60. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.
