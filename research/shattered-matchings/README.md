# Shattered matchings in maximal intersecting families

Research for [issue 3328](https://github.com/1337isnot1337/solved-conjectures/issues/3328), 27 December 2026. **Written arguments, not yet independently reviewed.**

Target: Problem 15 of P. Frankl and J. Pach, *Shattered matchings in intersecting hypergraphs* ([arXiv:2005.04880, page 10](https://arxiv.org/pdf/2005.04880v1#page=10)).

- `PROOF.md`: the largest size guaranteed in every maximal intersecting family of subsets of an $`n`$-element set is $`(1/(2r-1)+o(1))n`$ for systems of disjoint $`r`$-element sets. For matchings this is $`(1/3+o(1))n`$.
- `SLICE.md`: a partial result for families of $`n/2`$-element sets. The upper bound for matchings becomes $`(2/7+o(1))n`$. The known lower bound is $`n/4`$, and the gap stays open.
- `SEPARABLE.md`: the exact value of $`s(n,t)`$, which closes the gap in Theorem 6 of the paper, and a note that Problem 17 follows from a theorem of Füredi and Quinn (1983).
- `check_small.py`: tests the shattering criterion and the lower bound on every maximal intersecting family with $`n\le6`$, and both formulas of `SEPARABLE.md` on all families with $`n\le4`$. It does not test the asymptotic upper bounds.
