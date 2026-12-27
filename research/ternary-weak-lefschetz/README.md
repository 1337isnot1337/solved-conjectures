# Weak Lefschetz in three variables

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3223](https://github.com/1337isnot1337/solved-conjectures/issues/3223)

**Partial result.** In characteristic zero, does every standard graded Artinian Gorenstein algebra of embedding dimension three have a linear form whose multiplication has maximal rank in every degree? This is [Migliore and Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10). We give two restrictions on a possible counterexample.

## The last increases of the Hilbert function

Write $`A=S/I`$ with $`S=\mathbf k[x_0,x_1,x_2]`$, $`e`$ for the socle degree, $`h_i=\dim A_i`$, $`g_i=h_i-h_{i-1}`$ and $`\nu_i`$ for the number of minimal generators of $`I`$ of degree $`i`$. Set $`h_{-1}=0`$ and $`m=\lfloor e/2\rfloor`$.

* If $`e=2m+1`$, weak Lefschetz holds whenever $`g_m-\nu_{m+2}\le2`$. In particular it holds if $`g_m\le3`$, with no restriction on $`g_{m-1}`$.
* If $`e=2m`$, it holds whenever $`g_m\le1`$ or $`g_{m-1}\le4`$.

Thus the maximum $`h_m`$ in a counterexample must be at least $`4m-2`$ in odd degree or $`5m-8`$ in even degree. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ternary-weak-lefschetz/MIDDLE-GROWTH.md) uses a projection of the matrix of relations. Maximal minors of the projected matrix control the base scheme of the equations through the middle. This permits a vector bundle argument in rank at most two, even when the generator degrees vary.

## Separation on a line

By [Boij, Migliore, Miró-Roig, Nagel and Zanello, Lemma 2.4 and Corollary 2.5](https://arxiv.org/pdf/1302.5742#page=4), it suffices to settle the compressed case $`e=2d-1`$, $`I_{d-1}=0`$. In this case the first criterion applies if the degree-$`d`$ equations have at least $`d-2`$ independent linear relations. Indeed $`g_{d-1}=d`$ and $`\nu_{d+1}`$ counts these relations by [§2 of the separation proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ternary-weak-lefschetz/SEPARATION.md#2-the-equations-in-the-first-degree).

For every such compressed algebra, even with fewer relations, the system $`I_d`$ [embeds a general line](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ternary-weak-lefschetz/SEPARATION.md). It separates any two distinct points and every tangent direction there. In particular no nonzero binary functional witnessing failure can have a quadratic annihilator. Weak Lefschetz asks whether these restrictions span **all** degree-$`d`$ forms on the line. The two results leave open, for instance, the compressed case in socle degree nine with one linear relation.

[Sources and independent checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ternary-weak-lefschetz/AUDIT.md) · Written proofs, without formal verification.
