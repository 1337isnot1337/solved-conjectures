# Symmetric integer matrices and powers of polynomials in every fixed degree

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3333](https://github.com/1337isnot1337/solved-conjectures/issues/3333)

[Boris Bukh’s Problem 7](https://www.borisbukh.org/problems.html) asks for an algorithm to decide whether a power of a given integer polynomial is the characteristic polynomial of a symmetric integer matrix.

**Theorem.** For each positive integer $`d`$ there exists $`B_d`$ with the following property. If a positive power of a monic integer polynomial $`f`$ of degree $`d`$ occurs as such a characteristic polynomial, then $`f^m`$ occurs for some $`1\le m\le B_d`$. There are no restrictions on repeated roots, factorization or intermediate fields.

This gives **decidability for each fixed degree**. For each candidate exponent, a root bound for $`f`$ bounds the entries of a realizing matrix. One can therefore search a finite list. The proof does not give a way to compute $`B_d`$ from $`d`$. The existence of one algorithm for all degrees remains open.

[Mahmoud Elgamal](https://arxiv.org/pdf/2612.22046v2#page=2) proved decidability in degrees at most five and in each fixed degree for irreducibles generating primitive fields. He suggested studying the intermediate periods through the subfields. We fix a common order of largest possible rank along a putative sequence with unbounded least exponents. One realization supplies the ambient space. To keep its dimension fixed we need to transfer integral operators even when several local factors approach the same polynomial. This is where the nilpotent approximation in the local lemma enters.

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/symmetric-powers-fixed-degree/PROOF.md) · [Local transfer lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/symmetric-powers-fixed-degree/LOCAL.md) · [Prior work and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/symmetric-powers-fixed-degree/PRIOR-ART.md) · [Review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/symmetric-powers-fixed-degree/REVIEW.md)

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the theorem in degrees one and two, the reduction to a finite search, and separate steps of the argument. It does not prove the theorem in higher degrees. Two independent internal readers checked the local lemma and the global proof respectively.

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4020](https://github.com/1337isnot1337/solved-conjectures/pull/4020)).
