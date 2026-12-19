# Earlier construction with sparse exceptional intervals

**Partial result on [Erdős problem 66](https://www.erdosproblems.com/66).** Can a single set $`A`$ of positive integers have $`r_A(n)/\log n`$ tend to a positive finite constant through **all** integers? Here $`r_A(n)`$ counts ordered pairs of elements of $`A`$ with sum $`n`$, including diagonals.

## A sharp upper bound with sparse exceptional intervals

For every nondecreasing $`F(x)\to\infty`$ there is one set $`A`$, a constant $`c>0`$ and an exceptional set $`E`$ of logarithmic density zero such that

```math
c\log n\le r_A(n)\le\log n
\quad\text{for every sufficiently large integer }n,
```

and $`r_A(n)/\log n\to1`$ as $`n\to\infty`$ outside $`E`$. The exceptions can be limited to

```math
\sum_{\substack{n\le x\\n\in E}} \frac1n=o(F(x)\log\log x).
```

The same set gives the upper bound and attains its constant on the retained integers. The set can depend on $`F`$. The proof deliberately leaves room for sums between blocks at the cost of a drop to at most half the target on infinitely many intervals $`[x,2x]`$. The [all-integers limit](../README.md) is obtained by a different construction.

## Argument and evidence

The construction places a translated finite-field set in each row of a block of integers. The translations depend linearly on the row number. Fixing the sum of two row numbers fixes the total translation, which lets us count how often each field solution gives the correct integer carries. Selecting a sparse subset of the distant rows lengthens each block and reduces the total harmonic mass lost at the changes of scale.

- [Proof and exceptional-set estimate](PROOF.md)
- [Finite-field sets and control of sums with the past](PLANES.md)
- [Sources, attribution, comparison and checks](AUDIT.md)
- [Exact checker for the row and carry identities](check_rotation.py)

This is a written proof of a partial theorem. The finite checks are independent of the asymptotic argument. There is no Lean formalization or independent mathematical review.

## Citation

If you use this argument, please cite [the project](https://itsdavis.com/) and [this result and its sources](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-66-logarithmic-bases/). Credit the earlier authors for the steps identified in the [source comparison](AUDIT.md). Where author context helps, link Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).
