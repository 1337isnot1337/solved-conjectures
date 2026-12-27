# Ivan–Leader–Zamboni on monochromatic initial sums

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Yes.** In every finite coloring of the positive integers there is a strictly increasing sequence of positive integers $`y_1,y_2,\ldots`$ for which all the sums
```math
\sum_{i=1}^k a_i y_i,
\qquad k\ge1,\quad a_1=a_k=1,\quad a_i\in\{1,2\},
```
have one color. This answers [Ivan, Leader and Zamboni, Question 5](https://arxiv.org/pdf/2010.09081v2#page=17), asked again as [Ivan, Question 7.1](https://arxiv.org/pdf/2310.18163#page=15).

For example, at length four the same color must occur on all four integers
```math
\begin{aligned}
y_1+y_2+y_3+y_4,\qquad & y_1+2y_2+y_3+y_4,
\\ y_1+y_2+2y_3+y_4,\qquad & y_1+2y_2+2y_3+y_4.
\end{aligned}
```
At length five these four choices extend to eight. The proof maintains a condition that allows all choices to extend together, indefinitely.

## A density theorem

Fix any integer $`q\ge2`$. If a set $`A`$ occupies a positive fraction of arbitrarily long intervals of positive integers, we can require all the sums to lie in $`A`$, with each interior coefficient chosen independently from $`\{1,q\}`$. The sequence may depend on $`q`$ and $`A`$. The color statement follows by taking $`q=2`$ and choosing a cell of positive upper Banach density.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ivan-leader-zamboni-initial-sums/PROOF.md) uses a probability measure on pairs. When the sequence gains a term $`n`$, one point moves forward by $`(q-1)n`$ and the other moves backward by the same amount. The extension test reduces to five positions. For $`q=2`$ a five-term arithmetic progression supplies those positions. For general $`q`$ we use a progression of length $`q^2+1`$.

Every sum starts with $`y_1`$ and uses every term through $`y_k`$. The question about arbitrary finite subsums together with consecutive weighted triples is separate. The [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ivan-leader-zamboni-initial-sums/AUDIT.md) explain the distinction and record the internal mathematical reviews. This is a written proof without Lean verification.
