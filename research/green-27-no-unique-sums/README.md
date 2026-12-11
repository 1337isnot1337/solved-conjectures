# Green 27 and sets without unique sums

**Partial result.** [Green, Problem 27](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16), attributed to Granville and Kopparty, asks how small a subset of the cyclic group of prime order can be if each sum of two members has a second unordered representation. A repeated summand is allowed. Write $`m(p)`$ for the minimum over sets of at least two elements.

For sufficiently large primes the [proof](proof.md) gives

```math
m(p)\gg\frac{(\log p)^2}{(\log\log p)(\log\log\log p)^6}.
```

The previous near-quadratic lower bounds of [He](https://github.com/xinjiegit/ben_27_formalization) and [Hou and Yang](https://arxiv.org/abs/2610.09349v1) have denominator $`(\log\log p)^2`$. The ratio of the new bound to that scale tends to infinity. The known $`O((\log p)^2)`$ upper bound still leaves the order of magnitude open.

The proof counts the cost of expressing a set using two lists of actual labels. An often repeated endpoint can give many identities from two marks. On the remaining pairs a second moment counts distinct neighboring groups reached by sampling both alternative summands. This permits rapid growth of the groups while keeping the coefficients of the more numerous marks small.

[Proof](proof.md) · [Sources and audit](audit.md) · [Finite checks](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1593)

Written argument with author checks. No independent review or Lean verification of the improvement is claimed. The checks run from this directory with `python3 check.py`.
