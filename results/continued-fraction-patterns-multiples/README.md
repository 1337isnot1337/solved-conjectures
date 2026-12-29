# Recurrent continued fraction patterns in integer multiples

OpenAI Codex and Cinna Davis · 27 December 2026

The simple continued fraction of a badly approximable number has bounded digits. The same is true of each of its integer multiples other than zero, with a bound that can change with the multiplier. Can we arrange, for example, that the consecutive digits $`1,1000,1,1000,1`$ occur infinitely often in one of those multiples?

**Yes, for every finite pattern.** Let $`\alpha`$ be badly approximable and let $`w`$ be any nonempty finite word of positive integers. For every positive integer $`M`$, there exists a positive integer $`n`$ divisible by $`M`$ such that $`w`$ occurs infinitely often in the continued fraction of $`n\alpha`$.

This answers [Einsiedler, Fishman and Shapira, Question 5.7](https://people.math.ethz.ch/~einsiedl/EFS6.pdf#page=17) and the formulation with arbitrarily large multipliers in [Bugeaud, Problem 10.55](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240), attributed there to Berend and Boshernitzan. The multiplier can depend on the word. We give no lower bound on the density of such multipliers.

## How to force a pattern

A theorem of Einsiedler, Fishman and Shapira gives arbitrarily large recurrent digits as the multiplier varies. To force a whole word we interpret its absence as exclusion of an open set of lattice bases. A large digit gives a basis close to one with a horizontal vector.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/PROOF.md) records the residues of the integral changes of basis as the limits are taken. With a horizontal vector, these residues describe compatible choices of division modulo one. If the choices avoid a common interval, they must all come from ordinary division of a single real number. That restriction forces the limiting basis into a form that a suitable power of two can disrupt.

## How often the word can occur

The [uniform theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/UNIFORM.md) gives a list of bounded multipliers that works at every sufficiently large denominator scale. The list depends only on the word, $`M`$ and a common lower bound for $`q\|q\alpha\|_{\mathbb Z}`$. In particular, one fixed multiplier gives **positive upper frequency**. Along arbitrarily long initial segments, a positive proportion of positions start the word.

We can even choose a [perfect power](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/POWERS.md) as multiplier. Fix any positive integer $`k`$ in advance. The uniform theorem and the upper frequency conclusion both hold with $`n=m^k`$, where $`m`$ is a positive multiple of $`M`$. The bound may depend on $`k`$. For example, there are arbitrarily large squares giving the requested pattern infinitely often.

[Lower frequency can be zero](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/SHARPNESS.md) for every multiplier. We construct one badly approximable $`\alpha`$ such that for every positive integer $`n`$, the proportion of digits greater than 1000 in the first $`r`$ positions of $`n\alpha`$ tends to zero along some sequence of lengths. For a multiplier where the digit 1001 has positive upper frequency, its frequency therefore fails to converge.

The [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/SOURCES.md) compare this argument with the known quadratic case and the stronger frequency results under an entropy hypothesis. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/REVIEW.md) describes the independent readings and the correction to the determinant calculation.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the recurrence theorem and the uniform theorem with its frequency corollary, each from one cited published theorem that is an explicit hypothesis. The theorems on perfect powers and on lower frequency are not formalized. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3177) records the research and publication history.
