# Bukh’s conjecture on graph eigenvalue multiplicity

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3281](https://github.com/1337isnot1337/solved-conjectures/issues/3281)

Fix a totally real algebraic integer $`\lambda`$ of degree $`d>1`$. In a simple graph on $`n`$ vertices, its multiplicity as an adjacency eigenvalue is at most $`n/d`$. Every algebraic conjugate has to occur just as often. [Boris Bukh asked](https://arxiv.org/pdf/1508.00145v5#page=7) whether the graph can attain this bound up to an error of smaller order than $`n`$.

**Yes.** For the maximum $`E_s(n,\lambda)`$ over all such graphs we prove
```math
 \frac nd-O_\lambda\!\left(\frac n{\log n}\right)
 \le E_s(n,\lambda)\le\frac nd .
```

The difficulty already appears for symmetric integer matrices. Some $`\lambda`$ cannot occur in such a matrix with only their conjugates as eigenvalues. We show that in a matrix of order $`4dm`$ one can always achieve multiplicity at least $`4m-1`$. Where exact representation fails, this is the best possible integer.

The [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-graph-multiplicity/PROOF.md) proves the integer result and the conjectured asymptotic. Its key step combines separate changes of basis at the primes at a cost of one eigenspace dimension. The [quantitative proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-graph-multiplicity/RATE.md) allows a second dimension and an extra coordinate to bound the entry sizes before converting the matrices into graphs.

Bukh’s sharper $`O_\lambda(\sqrt n)`$ error for representable numbers remains stronger in those cases. We do not determine the optimal graph error in general.

[Earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-graph-multiplicity/PRIOR-ART.md) · [Independent readings and hand checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-graph-multiplicity/REVIEW.md)

Written proof. No Lean formalization.
