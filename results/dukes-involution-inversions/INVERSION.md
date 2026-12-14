# Step-two log-concavity of inversions in involutions

**Proposed affirmative solution to [W. M. B. Dukes, Conjecture 4.1(ii)](https://arxiv.org/pdf/math/0412222#page=11).** For $`n\ge4`$, let $`a_{n,i}`$ count the permutations of $`n`$ letters that square to the identity and have $`i`$ ordinary inversions. Include the identity. Then

```math
 a_{n,i}^2\ge a_{n,i-2}\,a_{n,i+2}
 \qquad\left(2\le i\le\binom n2-2\right).
```

The only cases of equality are $`(n,i)=(4,2),(4,4),(6,3),(6,5)`$. Equivalently, the even and odd subsequences are separately log-concave. This answers [Hart and Rowley, Conjecture 6.1(a)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17) with the rank shifted by one. The omitted small symmetric groups have at most two entries in either parity.

## Proof

A recurrence by the last letter gives

```math
 F_n=F_{n-1}+(t+t^3+\cdots+t^{2n-3})F_{n-2},\qquad F_0=F_1=1.
```

Here $`F_n=\sum_i a_{n,i}t^i`$. When one expands the desired determinant using this recurrence, the mixed term can have either sign. Even a proof of log-concavity for each fixed number of transpositions would have to handle mixtures. We instead adjust the weights of the permutations to test any given coefficient in the middle of a probability distribution.

1. The [finite certificate](FINITE.md) treats $`4\le n\le4095`$ and identifies the four ties. Henceforth $`n\ge4096`$.
2. Choose $`z=e^s\gt 0`$ so that the law proportional to $`a_{n,j}z^j`$ has mean $`i`$. Such $`s`$ exists uniquely by strict increase of the mean from zero to the degree. For this law it suffices that the mass at $`i`$ strictly exceed the arithmetic mean of the two masses at $`i-2,i+2`$. Indeed the weight factors cancel upon comparison to the geometric mean.
3. The [path construction](PATH.md) realizes this law as a random matching with independent odd digits conditional on the matching. Fourier inversion expresses the required arithmetic comparison by a positive integral test. The [Fourier estimate](FOURIER.md) gives a lower bound for that integral for independent sums in terms of variance, third moments and a possible shift of the mean.
4. If $`-1/80\le s\le\log2`$, the [middle-range proof](MIDDLE.md) bounds the variation of the conditional means by studying which vertices are uncovered. It controls the parity probabilities and shows that the positive contribution from typical matchings exceeds both the shift losses and the contribution of exceptional matchings.
5. For $`s\ge\log2`$ the [upper-tail proof](RIGHT.md) reverses the polynomial. The cost of moving uncovered vertices from their least possible positions is twice the size of a partition. This gives the needed moment bounds and permits a direct calculation in the last 128 places.
6. For $`s\le-1/80`$ the [lower-tail proof](LEFT.md) uses a direct calculation through index 60. Further out, it removes the caps on the digits in a long suffix, with a quantified error. The modified suffix is a sum of independent products of Bernoulli and geometric-type variables. Its Fourier decay controls both parities at once.

These ranges exhaust every admissible index, with strict inequality throughout the unbounded part. This proves the assertion.

In particular each parity profile is unimodal. For $`n\ge7`$ positivity at all interior indices follows already from strictness. For $`4\le n\le6`$ it follows from the small rows, including positivity at the four ties. Thus zero entries do not separate positive terms, and adjacent positive ratios in each parity are nonincreasing.

## Status

Computer-assisted written proof with author checks. The [source and verification record](AUDIT.md) describes exactly which computations enter the proof, how to reproduce them and the limits of the prior-work search. No independent mathematical review or Lean verification. [Tracking issue #1689](https://github.com/1337isnot1337/solved-conjectures/issues/1689).
