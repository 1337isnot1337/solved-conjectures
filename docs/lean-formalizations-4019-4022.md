# Lean formalizations of four catalogue results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed these proofs with Claude Opus 5.6. The linked notes give the Lean statements and credit the authors of the written arguments.

## Invariant spanning trees

The [answer to Question 11.31 of Lyons and Peres](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/uniqueness-threshold-invariant-spanning-trees/FORMALIZATION.md) ([#4019](https://github.com/1337isnot1337/solved-conjectures/pull/4019)) is complete. A Cayley graph can have several infinite clusters at the uniqueness threshold and still admit an invariant random spanning tree. On another graph no such tree exists, and the probability of several infinite clusters at the threshold is less than one. The proof treats invariance under translations and under all graph automorphisms.

## Symmetric integer matrices

For [powers of monic integer polynomials](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/symmetric-powers-fixed-degree/FORMALIZATION.md) ([#4020](https://github.com/1337isnot1337/solved-conjectures/pull/4020)), Lean proves exponent bounds of one in degree one and four in degree two. In any fixed degree, a bound reduces the search for a realizing matrix to a finite list. The existence of a bound from degree three onward remains to be formalized.

## Pythagorean averages

The [vanishing, convergence and recurrence results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/FORMALIZATION.md) ([#4021](https://github.com/1337isnot1337/solved-conjectures/pull/4021)) take two published results as hypotheses. These are Theorem 3.1 of Frantzikinakis, Klurman and Moreira and Theorem 4.1 of Frantzikinakis and Mountakis.

## Geodesic counts

For [curves with a quadratic intersection bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/FORMALIZATION.md) ([#4022](https://github.com/1337isnot1337/solved-conjectures/pull/4022)), Lean proves that all three growth rates are at most one. The exact rate for large budgets on closed surfaces assumes the theorems of Huber and Lalley. The sharp upper bound for small budgets, two lower bounds and the invariant measure theorem remain outside the formalization.

## Related formalizations

With Claude Opus 5.6 Hossain contributed [three full proofs and one conditional proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-formalizations-3994-3997.md), [five further proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-formalizations-4000-4004.md), the [ranked excursion tests](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/FORMALIZATION.md) and [six proofs, one partial](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-formalizations-4010-4015.md). He used Claude Sonnet 5.5 for [finite transfer bounds for Sidon sumsets](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-153-sidon-gaps/FORMALIZATION.md).

Return to the [formalization index](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md).
