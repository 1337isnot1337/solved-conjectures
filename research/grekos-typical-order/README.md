# Grekos's typical order problem

[Issue 1575](https://github.com/1337isnot1337/solved-conjectures/issues/1575) tracks the problem, the first source audit and the scope of the claim.

**Partial result.** The [two-deletion argument](upper.md) proves $`4\le S(3)\le5`$, improving the reported upper bound by one. Here the two deletions are tested separately. Whether five is attained infinitely often in a single basis is the remaining question. The argument is a self-reviewed written proof with no independent review or formal verification.

[Grekos, Section 6](https://doi.org/10.5281/zenodo.8346384) asks for the value and gives the interval from four to six. See also [Lambert, Lê and Plagne, Sections 1 and 6](https://home.olemiss.edu/~leth/papers/additive_bases.pdf) and [Bienvenu, Girard and Lê, Section 1.4](https://arxiv.org/pdf/2002.03919). The proof uses the pair replacement idea in the former paper's order-two argument. Two successive missing sums force incompatible pair relations at order three. The extension to groups and to translation-invariant sets up to finite differences uses the same proof.

The exact-order maximum for a single deletion is a separate question in [issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395). [Issue 1530](https://github.com/1337isnot1337/solved-conjectures/issues/1530) gives a lower bound for the typical order starting at four. [Yan's theorem](https://arxiv.org/abs/2612.11282) about deleting a triple from a basis of order three does not require any of the three separate deletions to increase the order by two.
