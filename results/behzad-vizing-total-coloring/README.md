# Behzad–Vizing Total Colouring Conjecture

**Lean status:** none.

For an independent side and a maximum-degree-two induced complement, a maximum-degree-saturating bipartite matching certificate reserves one odd-cycle edge per cycle. Under this certificate the total chromatic number is at most maximum degree plus two. Ordinary Total Colouring remains open. Direct written self-audit only; no independent mathematical review, Lean verification, or priority claim.

[Written structural proof](PROOF.md) · [Scope and audit](AUDIT.md).

## Reserved edge palettes

[Proof](RESERVED-EDGE-PALETTES.md). An independent side and a bipartite induced remainder admit ordinary total colouring with Delta+2 colours under the stated reserved-edge flow and matching conditions. Includes the automatic regular-remainder family of arbitrary internal degree. Unrestricted TCC remains open. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d6036025afd0dae48d91dac976a3ceb7befad9f7/research/behzad-vizing-reserved-edge-palettes.md), blob 6bafa4ad6b14a3cf89c6a3752819ffbc44169a84. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Edge-only colour gluing

[Proof](EDGE-ONLY-GLUING.md). An edge-only internal total colour lifts across the stated bipartite reserve, including monopolar graphs with the specified crossing degrees. Unrestricted TCC remains open. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d379f03a3c3d66067a577954ac2739390d0344b1/research/behzad-vizing-edge-only-gluing.md), blob f6d582a25a487ce37d2225e2994cb8cf71ccfd9e. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

## Independently permuted palettes

[Proof](PERMUTED-PALETTES.md). Independent palette permutations give a sufficient colouring condition and an asymptotically sharp logarithmic obstruction for the two-palette method on odd clique cores. Unrestricted TCC remains open. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/76a4058bf11a5670d9354b7cb6c10f1091418dcf/research/behzad-vizing-permuted-palettes.md), blob 62d081ee965bfde2eb1c1b996cf35da234a2ebe6. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.

**Prior-art scope.** Chen, Folz and Shan v66 Theorem 1.2 claims the unconstrained bound at every sufficiently large maximum degree and precedes this note. The scope here is a finite fixed-palette extension criterion and a failure threshold of that method. See the proof for the pinned citation and what was checked.

## Typed clique crossing repairs

[Proof](TYPED-CLIQUE-CROSSINGS.md). A joint flow selects all typed crossing repairs and the extra crossing-colour matching. The exact conclusion preserves the stated palette roles; it does not claim an unconstrained large-degree result. [Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/ae2ed861991c782a3c9e85670a14e2417639cc22/research/behzad-vizing-typed-clique-crossings.md), blob 432fcaa315582838e4879dd6fee4cd36f4f2ae60. Direct written self-audit only; no independent mathematical review, Lean formalization or priority claim.
