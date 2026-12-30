# Fremlin’s question on invariant measures of homogeneous compact spaces

Claude and Cinna Davis · 27 December 2026

A compact group has only one invariant probability measure, its Haar measure. David Fremlin asks in his treatise [*Measure Theory*](https://www1.essex.ac.uk/maths/people/fremlin/chap44.pdf) (Volume 4, Problem 442Z) whether the group structure is needed for this:

> Let $`X`$ be a compact Hausdorff space, and $`G`$ the group of autohomeomorphisms of $`X`$. Suppose that $`G`$ acts transitively on $`X`$. Does it follow that there is at most one $`G`$-invariant Radon probability measure on $`X`$?

He writes there that he knows no example with two such measures even if $`G`$ is only a transitive group of homeomorphisms. That version is Problem FK in his [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf).

**The answer is no.** There is a compact Hausdorff space $`X`$ in which any two points are exchanged by a homeomorphism, and whose invariant Radon probability measures form a segment with two different end points. The space is zero-dimensional, separable and first countable. The construction uses only the usual axioms ZFC.

For a transitive group that need not contain all homeomorphisms there is a simpler example. On the Cantor set there are two different probability measures without atoms such that the homeomorphisms preserving both of them act transitively.

## Idea

1. Start with a Cantor set $`B`$ whose basic pieces have two types. A piece of one type splits into many pieces of the same type and one piece of the other type. The numbers grow so quickly that the types are never mixed completely. So the group of all exchanges of pieces of equal size and type has two different invariant measures.
2. Two clopen sets can be exchanged by the group if and only if both measures agree on them. So any two points can be exchanged by a homeomorphism that is built from infinitely many such exchanges.
3. The Cantor set itself has many more homeomorphisms. To remove them, split every point $`a`$ of a suitable set $`A`$ into two points, which belong to two halves of $`B\setminus\{a\}`$. The two measures of the halves are chosen in the countable group of values that clopen sets have. This keeps the space homogeneous.
4. The set $`A`$ is chosen by a transfinite recursion that treats every possible homeomorphism once. If a homeomorphism does not agree with an exchange of pieces at uncountably many points, one of these points is put in $`A`$ and its image is kept out of $`A`$. A split point cannot be mapped to a point that is not split. So such homeomorphisms do not exist.
5. All other homeomorphisms agree with exchanges of pieces outside a countable set, so they preserve both measures.

## Relation to earlier work

Eric van Douwen [constructed](https://doi.org/10.1016/0001-8708%2884%2990049-5) in 1984 a homogeneous compact space with an invariant measure that is unique up to a constant factor. His space also comes from a transfinite construction. For the Cantor set, groups of homeomorphisms that preserve one or several given measures were studied by [Akin](https://doi.org/10.1090/S0002-9947-04-03524-X) and by [Ibarlucía and Melleray](https://arxiv.org/abs/1511.09280), and the simpler example is close to their work.

The space $`X`$ is not metrizable. For metrizable spaces the question for the group of all homeomorphisms is not answered here.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).

The proof uses no computation.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and Remark 1. The example for Problem 442Z is nonmetrizable. The Cantor set suffices for Problem FK. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3432).
