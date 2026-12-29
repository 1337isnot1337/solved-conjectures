# Sharp constants for minimal distinct covering systems

[Proof](proof.md) · [Question and prior results](sources.md) · [Self-audit](audit.md) · [Finite check](check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1461)

How many ways are there to cover all integers by residue classes with distinct moduli between $2$ and $x$, if every class must have an integer it alone covers? Let $F(x)$ count these systems and $k(x)$ be their largest possible number of classes. The answer to [Pedro Martins's Question 6.7](https://zenodo.org/records/23427851) is
```math
\log F(x)\sim(1-\log 2)x\log x,\qquad k(x)\sim(1-\log 2)x.
```

[Star Fleet Math](https://www.starfleetmath.com/solutions/3ba934e6-6256-435e-bbd1-2a2ddc1ac5a7) gave the estimate $`\log\log F(x)\sim\log x`$ for [Erdős 1188](https://www.erdosproblems.com/1188). [Pedro Martins](https://doi.org/10.5281/zenodo.23427851) obtained the order $`x\log x`$ for $`\log F(x)`$ and the upper constant $`1-\log 2`$ for both limits. A prime greater than $\sqrt x$ cannot occur in any modulus. The new construction reaches both bounds by using almost every integer left by this restriction.

The proof first uses small congruences to make the remaining integers carry labels. A binary linear code lets almost every eligible large modulus distinguish all the words in its group. Each bijection between words and moduli gives classes with private integers. The last section shows how to prescribe subsets of a large set of moduli and how rarely a system omits a positive fraction of eligible moduli.

Minimality here concerns deleting the given classes. A smaller set of moduli may cover after the residues are changed. The result does not address [irreducible sets of moduli](https://www.erdosproblems.com/1189) or the packing problem suggested by the wording of the 1980 survey.

**Verification.** Written proof, self-audit and exact finite example. No independent mathematical review has occurred.

**Lean status:** full. [`Erdos1188CoveringSystems.lean`](../../lean/Conjectures/Erdos1188CoveringSystems.lean) proves the new lower bounds for $`F(x)`$ and $`k(x)`$, and [`Erdos1188MartinsUpperBound.lean`](../../lean/Conjectures/Erdos1188MartinsUpperBound.lean) proves Martins’s upper bounds and both limits. Only the standard axioms are used. The statement on prescribing large moduli in the proof’s last section is not formalized. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Sharp counting and size limits for minimal distinct covers](../../integrations/prove2me/missions/erdos-1188-covering-systems/goal.lean) · [@vincentmele](https://prove2.me/submissions/2ffdce40-4308-49df-876b-b06fc04cdbf7) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/erdos-1188-covering-systems.lean)

  For minimal covering systems with distinct moduli from 2 to x, the logarithm of their count divided by x log x and their maximum number of classes divided by x both tend to 1 − log 2, answering Pedro Martins’s Question 6.7. Pedro Martins proved both upper bounds. @FarzanAhmedHossain formalized the lower bounds using Claude Opus 5.5 and the upper bounds and limits using Claude Opus 5.6. @vincentmele ported the proofs to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/008a1e48606a89fd39baa4c22cd14b9901707423/lean/Conjectures/Erdos1188MartinsUpperBound.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
