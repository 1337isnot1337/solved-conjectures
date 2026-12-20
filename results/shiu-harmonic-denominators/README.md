# Shiu’s harmonic denominator counting conjecture

For how many indices through $x$ does the harmonic number have the largest possible denominator, the least common multiple of the integers through its index? Peter Shiu conjectured that this count lies between two fixed positive multiples of $x/\log x$ for all large $x$. The two bounds cannot both hold. [Shiu, page 2](https://arxiv.org/pdf/1607.02863#page=2)

**Result.** Given any fixed $A>1$, there are arbitrarily large $x$ for which every harmonic denominator at an integer index in $[x,Ax]$ is smaller than its corresponding least common multiple. The counting function stays constant throughout that interval. Comparing Shiu’s two bounds at its endpoints gives a contradiction for sufficiently large fixed $A$. Whether there are infinitely many full denominators, the open half of Erdős problem 291, remains unresolved. [Proof](PROOF.md) · [Erdős problem 291](https://www.erdosproblems.com/291)

**Lean status:** partial. [`ShiuHarmonicDenominators.lean`](../../lean/Conjectures/ShiuHarmonicDenominators.lean) proves the gap theorem and the refutation of the two-sided estimate, using only the standard axioms. Kronecker’s simultaneous approximation theorem is proved in the module. Emsalem’s published hyperplane bound enters as an explicit hypothesis and is not formalized. See the [formalization scope](FORMALIZATION.md).

**Verification.** The proof received an independent internal mathematical review. An exact rational-arithmetic check reproduces the cancellation interval from 54 through 87 reported by Shiu. The general gap theorem follows from the written proof. [Review and source audit](REVIEW.md) · [Finite check](check_example.py)

This result arose during the Erdős worker 41 investigation of harmonic denominators. If you use it, please cite Cinna Davis’s project and this result, and credit Shiu for the conjecture and the cited authors for their underlying theorems. [Project](https://itsdavis.com/) · [Result source](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/shiu-harmonic-denominators)
