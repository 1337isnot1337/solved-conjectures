# Bukh’s conjecture on graph eigenvalue multiplicity

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3281](https://github.com/1337isnot1337/solved-conjectures/issues/3281)

Fix a totally real algebraic integer $`\lambda`$ of degree $`d>1`$. In a simple graph on $`n`$ vertices, its multiplicity as an adjacency eigenvalue is at most $`n/d`$. Every algebraic conjugate has to occur just as often. [Boris Bukh asked](https://arxiv.org/pdf/1508.00145v5#page=7) whether the graph can attain this bound up to an error of smaller order than $`n`$.

**Yes.** For the maximum $`E_s(n,\lambda)`$ over all such graphs we prove
```math
 \frac nd-O_\lambda\!\left(\frac n{\log n}\right)
 \le E_s(n,\lambda)\le\frac nd .
```

The difficulty already appears for symmetric integer matrices. Some $`\lambda`$ cannot occur in such a matrix with only their conjugates as eigenvalues. We show that in a matrix of order $`4dm`$ one can always achieve multiplicity at least $`4m-1`$. Where exact representation fails, this is the best possible integer.

The [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/PROOF.md) proves the integer result and the conjectured asymptotic. Its key step combines separate changes of basis at the primes at a cost of one eigenspace dimension. The [quantitative proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/RATE.md) allows a second dimension and an extra coordinate to bound the entry sizes before converting the matrices into graphs.

Bukh’s sharper $`O_\lambda(\sqrt n)`$ error for representable numbers remains stronger in those cases. For other numbers the logarithmic error can be necessary.

## When is the error sharp?

[Bukh also asked](https://arxiv.org/pdf/1508.00145v5#page=23) whether a gap of at least $`c\sqrt n`$ is unavoidable for some fixed eigenvalue. Our [second-term result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/DEFICIT.md) gives
```math
 E_s(n,2\cos(2\pi/21))=\frac n6-\Theta(n/\log n).
```
The same order of deficit holds for infinitely many other fixed eigenvalues. If too few eigenvalues fall outside the conjugate set, integrality of the matrix powers forces a monic integer polynomial with a root between each consecutive pair of conjugates. For the degree-six example such a polynomial does not exist.

In degree two, the deficit stays bounded when the conjugates sum to $`-2,-1`$ or $`0`$. Otherwise it has order $`\sqrt n`$. The complete classification in higher degrees remains open.

[Second-term question](https://github.com/1337isnot1337/solved-conjectures/issues/3319) · [Sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/DEFICIT-SOURCES.md) · [Review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/DEFICIT-REVIEW.md)

[Earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/PRIOR-ART.md) · [Independent readings and hand checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/REVIEW.md)

**Lean status:** full. [Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3808) and Claude Opus 5.6 [formalized the limit, error estimate and second-term results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/FORMALIZATION.md).
