# Squares of totally real quintics of even discriminant

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3359](https://github.com/1337isnot1337/solved-conjectures/issues/3359)

[Mahmoud Elgamal, Conjecture 21](https://arxiv.org/pdf/2612.22046v2#page=9) asks whether the square of every monic irreducible totally real quintic over the integers is the characteristic polynomial of a symmetric integer matrix.

**Theorem.** This holds for every such quintic of even discriminant. The matrix has order ten. The hypothesis is on the discriminant of the polynomial, so it includes fields of odd discriminant when the power basis has even index.

Start with a self-adjoint action on a positive definite unimodular lattice of rank ten. If the lattice is nonstandard, a short characteristic vector gives two orthogonal unit vectors. A repeated factor of the polynomial modulo two allows us to change the lattice while keeping these units. One of two choices removes the characteristic vector. [Elkies’ theorem](https://arxiv.org/pdf/math/9906019#page=1) then forces the standard lattice, whose orthonormal basis gives the matrix.

This is a **partial result**. For odd polynomial discriminant the reduction is square-free, and that change of lattice is unavailable. The odd-discriminant case remains open.

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quintic-squares/PROOF.md) · [Review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quintic-squares/REVIEW.md) · [Sources and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quintic-squares/PRIOR-ART.md)

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem for every quintic in the statement with even polynomial discriminant. No published theorem is assumed. One independent internal reader checked the written proof.

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4013](https://github.com/1337isnot1337/solved-conjectures/pull/4013)).
