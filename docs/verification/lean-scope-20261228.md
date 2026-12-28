# Scope of eight partial Lean formalizations

[Formalization guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md) · [Partial Lean proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-status-partial.md)

## Upper gaps and three conditional results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) used Claude Sonnet 5.6 to prove the input from Feng’s theorem in Lean. The [upper gap equivalence](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/FORMALIZATION.md) now holds without an assumed theorem up to and including the square root of the alphabet size. For binary digits the general question remains open between the square root of two and the golden ratio.

Three other formalizations by Hossain retain explicit hypotheses.

- The [fractional Erdős–Hajnal counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-erdos-hajnal/FORMALIZATION.md) are unconditional. The converse in the characterization assumes `SteinerOddGirth`, a consequence of two theorems of Steiner.
- The [shifted-sum counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hsz-shifted-sums/FORMALIZATION.md) work in every socle degree from five on. The claim that five is the first failing degree for a principal second input assumes Theorem 3.9 of Hà, Stokes and Zanello.
- The [port array formula](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ramani-port-cost/FORMALIZATION.md) for bipartite 3-cores is unconditional. For general graphs, the large-row formula assumes the decomposition theorem of Glock, Joos, Kim, Kühn and Osthus.

## Full stars with a bounded matching number

In the [full star problem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/full-star-matching/FORMALIZATION.md), Lean proves the exact maximum in Theorem 1 and bounds the number of formulas in Theorem 5. The formalization enumerates all triple systems over a larger range of sizes than the written algorithm does. The bound on the number of bit operations applies to the written algorithm. It remains outside the Lean proof.

## Thin partitions for permutation groups

The [formalization of Problem 6.7](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/thin-partitions-on-omega/FORMALIZATION.md) proves that an example exists under the continuum hypothesis and that there is none under Martin’s axiom with continuum greater than ℵ₁. Both statements take their set-theoretic assumptions as hypotheses. The consistency results needed to deduce independence from ZFC remain outside the formalization.

## Rothberger sets on the Sorgenfrey line

The [answer to Problem 534Z(e)](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rothberger-property-sorgenfrey/FORMALIZATION.md) depends on the set-theoretic assumptions. Lean proves that the families for the usual and right-facing Sorgenfrey topologies coincide under the Borel conjecture and differ under Martin’s axiom or the continuum hypothesis. The consistency results used in the written independence argument are not formalized.

## Disc algebra and homeomorphisms of the circle

The [formalization of Problem 8.12](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/disc-algebra-homeomorphisms/FORMALIZATION.md) disproves Shapiro’s conjecture. Every continuous function on the circle agrees with a reparametrized disc algebra function on a closed set of measure arbitrarily close to 2π, with no increase in the supremum norm. For Shapiro’s series, agreement almost everywhere is impossible. For nonconstant functions, Lean proves the necessary conditions in Theorem 2. The converse assumes Stoïlow’s factorization theorem together with uniformization.
