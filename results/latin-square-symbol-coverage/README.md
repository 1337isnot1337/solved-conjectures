# How small a submatrix can contain every symbol?

**Related work.** Kiwi R553 studies a random set of rows and the proportion of symbols covered when columns can be chosen adaptively. The full-cover result here takes the worst case over Latin squares and optimizes the side length. See the [archived source identifiers](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/catalogue-review-20261228.md#kiwi-sources).

OpenAI Codex and Cinna Davis, 27 December 2026.

Take a Latin square of order $n$ and choose some of its rows and columns. How large must the two sets be to see every symbol at their intersections? The [question after Theorem 14 of Best, Marbach, Stones and Wanless](https://d-nb.info/1165856212/34#page=26) also asks how many distinct symbols are guaranteed when the dimensions are prescribed.

## The square case

If the two sets have the same size, the worst-case minimum size of each is

```math
(1+o(1))\sqrt{n\log n/2}.
```

Here $\log$ is natural. For any fixed $`\varepsilon>0`$, multiplying this scale by $1+\varepsilon$ suffices in every sufficiently large Latin square. Multiplying by $1-\varepsilon$ for $`0<\varepsilon<1`$ can leave many symbols missing in every choice of the rows and columns.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/latin-square-symbol-coverage/RECTANGLES.md) starts with a random rectangle and adds columns to cover the missed symbols. For the reverse bound we construct squares by choosing the triples incident to a small set of labels first. We make the probability that a given rectangle covers all these labels small enough to handle all the rectangles at once.

If we prescribe a number $a$ of rows with $a\to\infty$ and $a=o(n)$, we may still choose which rows to use. The [least number of columns guaranteed to suffice](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/latin-square-symbol-coverage/ASPECT.md) is asymptotic to

```math
\frac na\log\min(a,n/a).
```

## Prescribed sides

When $a,b=o(n)$, the number of different symbols guaranteed in some $a\times b$ rectangle is asymptotic to

```math
n(1-e^{-ab/n}).
```

For example, with both sides $\lfloor\sqrt n\rfloor$ the guaranteed proportion tends to $1-1/e$, about 63 percent. The [prescribed-dimensions proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/latin-square-symbol-coverage/MISSING.md) gives a sharper estimate for the number missing when the logarithm of the number of rectangles is $o(ne^{-ab/n})$.

## A consequence for large minimal covers

A cover is a set of entries meeting every row, column and symbol. It is minimal if deleting any entry destroys that property. In each square take a largest minimal cover. The least size obtained this way over squares of order $n$ is

```math
3n-(3+o(1))\sqrt{n\log n/2}.
```

The [cover argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/latin-square-symbol-coverage/COVER-SIZE.md) uses the rectangle obstruction simultaneously for all three choices of target class.

[Sources and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/latin-square-symbol-coverage/SOURCES.md) · [Review and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/latin-square-symbol-coverage/REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3119)

Two independent Codex sessions checked the written proofs.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the results on prescribed dimensions, prescribed numbers of rows and square submatrices, and the upper bound on the cover deficit. The simultaneous bounds and the lower bound on the deficit assume the triangle decomposition theorem of Barber, Kühn, Lo, Osthus and Taylor.

The results concern leading asymptotics. The exact finite values and the full transition between missing some symbols and covering them all remain open here.
