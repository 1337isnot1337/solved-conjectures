# Green 27 and sets without unique sums

**Partial result.** [Green, Problem 27](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16), attributed to Granville and Kopparty, asks how small a subset of the cyclic group of prime order can be if each sum of two members has a second unordered representation. A repeated summand is allowed. Write $`m(p)`$ for the minimum over sets of at least two elements.

For all sufficiently large primes the [proof](proof.md) gives
```math
m(p)\gg \frac{(\log p)^2}{(\log\log\log p)^8}.
```

The earlier estimates of [He](https://github.com/xinjiegit/ben_27_formalization) and [Hou and Yang](https://arxiv.org/abs/2610.09349v1) have denominator $`(\log\log p)^2`$. The [first version here](https://github.com/1337isnot1337/solved-conjectures/blob/8e8a2fee6ae5c814d57b42d2507ef4fbc9d6bd80/research/green-27-no-unique-sums/proof.md) retained a factor $`\log\log p`$. The remaining gap to the known upper bound of order $`(\log p)^2`$ is a power of the third iterated logarithm. The order of magnitude is still open.

The proof expresses the elements of a set using a few named elements. A determinant then limits the size of the prime. The cost depends on the sizes of the coefficients in those expressions. To keep them small, we choose which two positions in a sum equation to sample according to where the alternative summands lie. A separate step handles exceptional elements while allowing one unresolved representative per formula.

[Proof](proof.md) · [Sources and audit](audit.md) · [Forests and determinants](check.py) · [Repeated edges and substitutions](sampling_check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1593)

**Lean status:** none. Written proof with author checks. No independent review or external refereeing of this improvement.
