# Local covers and monochromatic trees

[Partial theorem](PARTITIONS.md) · [Matching lemma](MATCHING.md) ·
[Sources and author checks](CHECKS.md) · [Issue 1883](https://github.com/1337isnot1337/solved-conjectures/issues/1883)

How large a transversal can an $`r`$-uniform hypergraph require if
every $`k`$ edges can be met by $`r`$ points? For $`r\lt k`$ and
$`x=r/\log k\to\infty`$ there are examples requiring

```math
 \Omega\!\left(\frac{r^2\log\log x}{\log k}\right)
```

points. The examples are $`r`$-partite. One may choose the local
covers to be pairwise-intersecting edges. The result improves the
lower bound in the middle range of the questions of Bucić, Korándi
and Sudakov and of Bradač and Bucić. It also gives a lower bound
for covering random graphs by monochromatic trees via the latter
authors' transfer. A gap remains to the upper bound of order
$`r^2\log x/\log k`$.

The proof chooses the potential local covers first. Independent
random partitions and a matching argument ensure that for every
small forbidden set there is an edge avoiding it while meeting
almost all those covers.

**Lean status:** none. Written proof, [finite diagnostics](check_partitions.py)
and author checks. No independent review.

## Separate cutoff draft

[Sharp tests with two choices in each part](BINARY.md) and
[unfinished extensions](CUTOFF-NOTES.md) address the cutoff question.
The unrestricted cutoff remains open.
