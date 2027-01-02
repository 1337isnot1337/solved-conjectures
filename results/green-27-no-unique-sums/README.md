# Green 27 and sets without unique sums

**Partial result.** [Green, Problem 27](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16), attributed to Granville and Kopparty, asks how small a subset of the cyclic group of prime order can be if each sum of two members has a second unordered representation. A repeated summand is allowed. Write $`m(p)`$ for the minimum over sets of at least two elements.

For all sufficiently large primes the [proof](proof.md) gives
```math
m(p)\gg \frac{(\log p)^2}{(\log\log\log p)^8}.
```

The earlier estimates of [He](https://github.com/xinjiegit/ben_27_formalization) and [Hou and Yang](https://arxiv.org/abs/2610.09349v1) have denominator $`(\log\log p)^2`$. The [first version here](https://github.com/1337isnot1337/solved-conjectures/blob/8e8a2fee6ae5c814d57b42d2507ef4fbc9d6bd80/research/green-27-no-unique-sums/proof.md) retained a factor $`\log\log p`$. The estimate here loses a power of the third iterated logarithm. [Hou and Yang withdrew their preprint on 19 December](https://arxiv.org/abs/2610.09349v2).

**Subsequent work.** [Zecheng Li, Theorem 1.1](https://zenodo.org/records/25440649/files/order.pdf#page=1) reports $`m(p)\asymp(\log p)^2`$ on 20 December 2026. [Mark Watson, Theorem 1](https://zenodo.org/records/25604343/files/GREEN27.pdf#page=1) reports the asymptotic $`m(p)\sim\tfrac12(\log_3 p)^2`$ on 24 December, with logarithm to base three. Both use unordered representations and allow repeated summands.

The proof expresses the elements of a set using a few named elements. A determinant then limits the size of the prime. The cost depends on the sizes of the coefficients in those expressions. To keep them small, we choose which two positions in a sum equation to sample according to where the alternative summands lie. A separate step handles exceptional elements while allowing one unresolved representative per formula.

[Proof](proof.md) · [Sources and audit](audit.md) · [Forests and determinants](check.py) · [Repeated edges and substitutions](sampling_check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1593)

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the determinant test, rigidity, the rectangle fact, the sampling estimates and the bound $`p\le4^{m(p)}`$ without hypotheses. The main bound is proved conditionally on the coefficient construction of Sections 2–6, which is taken as an explicit hypothesis. Written proof with author checks. No independent review or external refereeing of this improvement.
