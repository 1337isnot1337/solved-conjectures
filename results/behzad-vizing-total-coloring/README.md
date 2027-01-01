# Behzad–Vizing Total Colouring Conjecture

**Related work.** [Chen, Folz and Shan](https://arxiv.org/abs/2612.22204v2) report the $`\Delta+2`$ bound for sufficiently large maximum degree, even for loopless multigraphs of multiplicity at most two. This leaves the smaller degrees in the general conjecture. The structural criteria here have different hypotheses.

**Lean status:** partial. [Lean checks the matching certificate theorem](FORMALIZATION.md).

For an independent side and a maximum-degree-two induced complement, a maximum-degree-saturating bipartite matching certificate reserves one odd-cycle edge per cycle. Under this certificate the total chromatic number is at most maximum degree plus two. The theorem has a [Lean proof](FORMALIZATION.md). No independent mathematical review or priority claim.

[Written structural proof](PROOF.md) · [Scope and audit](AUDIT.md).

## Reserved edge palettes

[Proof](RESERVED-EDGE-PALETTES.md). An independent side and a bipartite induced remainder admit ordinary total colouring with Delta+2 colours under the stated reserved-edge flow and matching conditions. Includes the automatic regular-remainder family of arbitrary internal degree. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d6036025afd0dae48d91dac976a3ceb7befad9f7/research/behzad-vizing-reserved-edge-palettes.md), blob 6bafa4ad6b14a3cf89c6a3752819ffbc44169a84. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Edge-only colour gluing

[Proof](EDGE-ONLY-GLUING.md). An edge-only internal total colour lifts across the stated bipartite reserve, including monopolar graphs with the specified crossing degrees. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d379f03a3c3d66067a577954ac2739390d0344b1/research/behzad-vizing-edge-only-gluing.md), blob f6d582a25a487ce37d2225e2994cb8cf71ccfd9e. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Independently permuted palettes

[Proof](PERMUTED-PALETTES.md). Independent palette permutations give a sufficient colouring condition and an asymptotically sharp logarithmic obstruction for the two-palette method on odd clique cores. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/76a4058bf11a5670d9354b7cb6c10f1091418dcf/research/behzad-vizing-permuted-palettes.md), blob 62d081ee965bfde2eb1c1b996cf35da234a2ebe6. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

**Prior-art scope.** Chen, Folz and Shan v66 Theorem 1.2 claims the unconstrained bound at every sufficiently large maximum degree and precedes this note. The scope here is a finite fixed-palette extension criterion and a failure threshold of that method. See the proof for the pinned citation and what was checked.

## Typed clique crossing repairs

[Proof](TYPED-CLIQUE-CROSSINGS.md). A joint flow selects all typed crossing repairs and the extra crossing-colour matching. The exact conclusion preserves the stated palette roles; it does not claim an unconstrained large-degree result. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/ae2ed861991c782a3c9e85670a14e2417639cc22/research/behzad-vizing-typed-clique-crossings.md), blob 432fcaa315582838e4879dd6fee4cd36f4f2ae60. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Root-edge clique attachments

[Proof](ROOT-EDGE-CLIQUE-ATTACHMENTS.md). An exact fixed-palette scheme on cliques attached to a root clique is equivalent to edge-colouring a weighted attachment multigraph. Successive gluing handles inherited colour conflicts, and compatible coset ports give a finite Type 1 theorem. None is an unrestricted or priority claim. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/b85bafdcab9050762090ef7edc1e3dcb466f7622/research/behzad-vizing-root-edge-clique-attachments.md), blob a0ac84b074388f359b3bcb5f746e96db068f6fa5. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Successive edge-attached clique palettes

[Successive-clique theorem](SUCCESSIVE-CLIQUE-PALETTES.md) and [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/e1bcc5b7a3a052d6115c1567a804417b535c0588/research/behzad-vizing-successive-clique-palettes.md), blob 5bfc0886acee6c4be7be74d3d67ce355b5945369. Three explicit inherited-boundary tests extend the method to arbitrary-height edge-attached clique trees. Direct written self-audit only, no independent review or formalization.

## Coset-port Type 1 theorem

[Coset-port Type 1 theorem](COSET-PORT-LAMINAR-PALETTES.md) and [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/4ee9a253fe2eec9d7f173dbbd464f340b00e0a75/research/behzad-vizing-coset-port-laminar-palettes.md), blob 226269c7b64d1cdbaf81bd09b80dcafa5a7f3624. Two laminar families of subgroup cosets attain the Delta+1 bound under the stated odd clique attachments. Direct written self-audit only.

## Saturated core ports

[Proof](SATURATED-CORE-PORTS.md). The classical complete-graph embedding supplies a new saturated-core attachment certificate; prescribed omissions handle even clique attachments in exact finite Type 1 regimes. No unrestricted or priority claim. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/248031ebf3e14b5a31b1fc41f9ddcbdfd047ad29/research/behzad-vizing-saturated-core-ports.md), blob c5bb086ed1c52f46983753a1f7367d56547ed967. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Even-port colour omissions

[Even-port omission theorem](EVEN-PORT-COLOUR-OMISSIONS.md) and [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/cebfb4dc14689bad4fe17dc85992f71eec9d799b/research/behzad-vizing-even-port-colour-omissions.md), blob 3a7178f3b3ae2dd84f2df76892c7cb6edd40b3ae. Prescribed injections handle collisions at single and multiple tight contacts in a fixed Type 1 palette. Direct written self-audit only.

## Clique-hole crossing routes

[Proof](CLIQUE-HOLE-CROSSING-ROUTES.md). Finite crossing certificates use prescribed clique holes, a Hall flow, and local-size lists with either common or movable right vertex colours. These are constrained palette extensions, not an unrestricted resolution. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/8d65f68da771520e71834d7b63aa9ba8f413b984/research/behzad-vizing-clique-hole-crossing-routes.md), blob d1b37338187393fbf9e3dde20cadda7fc66999ef. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Two-sided clique Hall theorem

[Two-sided clique Hall theorem](TWO-SIDED-CLIQUE-HALL.md). Strong clique palettes via two-axis concentration give Type 1 in the stated asymmetric class. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/dc42896c3a9ea1a120abe74c18d6756b172b313f/research/behzad-vizing-two-sided-clique-hall.md), blob cea672041353d1772e6adbf645ee01d9f37305a3. Direct self-audit only.

## Logarithmic two-sided Hall

[Proof](LOGARITHMIC-TWO-SIDED-HALL.md). Two-sided finite palette routing gives Type 1 under the stated logarithmic bounds, and examples delimit the leading threshold of the fixed common palette method. This is not an unrestricted resolution. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/0bd3b191f17682eb0081717c8a729934f848c67a/research/behzad-vizing-logarithmic-two-sided-hall.md), blob 28d29ff2a80ef1f88e4ad85568429ee0760d6156. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.
