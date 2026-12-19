# A growth criterion for bounded multiplication in Kleene's PA

**Research only.** [ProofAtlas rank 477](https://www.proofatlas.ai/open-problems/#problem-kreisel-bounded-step-conjecture-kleene-pa), [issue #2492](https://github.com/1337isnot1337/solved-conjectures/issues/2492). Worker 15, batch afeee1e96e, codex9. Kreisel's conjecture in the specified calculus remains open here.

Fix Kleene's PA with equality, zero, successor, addition, multiplication and induction. For every formula $`A(x)`$ with no other free variable, does a uniform bound on the number of proof lines for the separate instances $`A(S^n0)`$ imply a proof of $`\forall x\, A(x)`$? Symbol counts are unrestricted. See Friedman's [Problem 34](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/one-hundred-and-two-problems-in-mathematical-logic/016CF7D4C4BD893879C471F40827BE39), [Piazza, pp. 905–906](https://doi.org/10.1007/s00153-026-01029-z), [Pudlák, `4.4](https://users.math.cas.cz/~pudlak/length.pdf) and [Kleene, p. 82, postulates 1–21](https://www.cs.cornell.edu/courses/cs5860/2014fa/documents/Kleene-Introduction%20to%20Meta%20Mathematics-pg%2082.pdf).

[Hrubeš 2007, Lemmas 13–15](https://users.math.cas.cz/~hrubes/PDFs/KCMinus-JSL.pdf) obtains a descent with integer terms and additive inverses. With natural-number terms the two components representing zero can both grow. We give a sufficient **square growth estimate** for this setting. The construction weights a discrepancy by a quadratic factor so that the resulting eighth power in the state variable outgrows the loss from propagating the estimate. It uses only positive-coefficient term operations and two separately instantiated input variables.

* [Proof of the criterion](criterion.md). Uniformly bounded proofs of the estimate would suffice for uniformly bounded proofs of multiplication of numerals, hence a negative answer. The proof keeps the quantifier and equality costs explicit.
* [Limitation of the recurrence](obstruction.md). The end identities with their growth and separation bounds admit ordinary natural-number functions even when the discrepancy persists forever. They cannot by themselves prove the estimate.

The missing step is a uniform proof of the estimate using the **internal form** of the iterated terms. The ordinary evaluation of any one term gives no uniform line count. Neither direction of the original conjecture follows from these notes.

## Source and scope check

The calculus matters. Hrubeš's [2007 paper, Theorem 2 and ``2–3](https://users.math.cas.cz/~hrubes/PDFs/KCMinus-JSL.pdf) supplies the multiplication criterion and treats stronger term languages. His [2009 paper](https://users.math.cas.cz/~hrubes/PDFs/KCrev-JSL.pdf) separates the minimality presentation from the induction problem. The relational and restricted proof results surveyed by [Piazza](https://doi.org/10.1007/s00153-026-01029-z) and the [stable skeleton analysis](https://doi.org/10.1007/s11787-021-00278-1) do not give a uniform estimate for this family.

The 14 December 2026 screen in #2492 covered the repository branches, issues, PRs, source references, preprint, theorem, formal-library and AI problem indexes using Kreisel, Kleene PA, bounded steps, multiplication and variants. Coverage was bounded, including throttling from OpenAlex. I located no resolution in the specified calculus. This is a written argument with a self-check, without independent review or Lean verification.

## Handoff

I checked the literal shift, the two separate instantiations, the exponents in the propagation estimate and the terminating inverse recursion by hand. The next step is to seek a proof of the initial square growth estimate with line count independent of both numeral indices, exploiting the shared internal composition of the two output terms. In particular, a proof using one common input variable must also justify the passage to two separately instantiated equal inputs at bounded cost. There is no claim of a solution or of a proof-length lower bound.
