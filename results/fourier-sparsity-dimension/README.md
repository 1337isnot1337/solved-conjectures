# The logarithmic gap in Fourier dimension

How many independent parities does a Boolean function need if its Fourier expansion has only $`s`$ nonzero terms? [Chakraborty, Mande, Mittal, Molli, Paraashar and Sanyal, Section 1.3](https://arxiv.org/pdf/2012.02335v2) ask whether the logarithm in [Sanyal's $`O(\sqrt s\log s)`$ upper bound](https://theoryofcomputing.org/articles/v015a011/v015a011.pdf) is necessary.

**The logarithm can be removed.** The [proof](PROOF.md) gives two bounds for every Boolean sign on a binary vector space.

| Quantity | Bound proved here |
| --- | --- |
| Dimension of the span of the Fourier support, equivalently the number of nonadaptive parity queries needed | $`O(\sqrt s)`$, optimal in order |
| Deterministic adaptive parity decision tree depth | $`O(s^{1/2-1/4000})`$ |

The first bound also gives the optimal worst-case order for deterministic one-way communication of XOR functions. The second gives a power saving over the square-root upper bound for adaptive queries. The polylogarithmic XOR log-rank conjecture remains open here.

**Adaptive queries.** [Harrison Green, Theorem 2](https://hexagonmath.org/pdf/2612.04765v1#page=1) reports the stronger depth bound $`2^{O(\sqrt{\log_2(2+s)})}`$ for binary inputs. This improves the second row above. The [fixed batch in part 3](https://hexagonmath.org/pdf/2612.04765v1#page=2) halves the sparsity on every answer, but later queries may still depend on those answers. The first row counts queries fixed in advance that determine the function completely. We have not rerun Green’s Lean files.

## How the argument works

When parities are queried, some Fourier terms fall in the same coset and can be combined. The proof finds a subspace of queries that identifies at least $`s^{1/2+1/4000}`$ terms per dimension on average, for all sufficiently large $`s`$. It allows the queries to work together, which matters because individual shifts can have small overlap with the spectrum.

The square of a Boolean sign is constant. Consequently each pair of distinct frequencies has a second pair with the same sum. The proof uses the signs of the coefficients to rule out concentration on pair sums from a small set of generators. It then builds a graph of four-term relations. A random walk and an entropy estimate turn these relations into approximate translation symmetries of a single probability distribution. Their span supplies a small space of queries.

## Related questions

On $`2m`$ variables the maximum dimension of an affine family of bent functions is consequently $`\Theta(2^m)`$. The [last section](PROOF.md) gives the reduction and an explicit family of dimension $`2^{m+1}-1`$. The [companion proof](../plateaued-fourier-rank/PROOF.md) determines the exact maximum in [Carlet's Open problem 3](https://opencryptology.org/2020/1587/versions/20240114T061314Z.pdf#page=13) and the exact affine rank in the [plateaued spectrum question](https://doi.org/10.17377/semi.2016.13.105) using a sharper bound in terms of the Fourier denominator.

## Lean verification

Lean proves both bounds for every Boolean sign on the dual of a finite binary vector space. The [normalized Walsh coefficients](../../lean/Conjectures/FourierSignInvert.lean) recover the sign by inversion. Sparsity counts every nonzero coefficient, including the constant coefficient when it is nonzero.

* The [projection theorem](../../lean/Conjectures/FourierSignGain.lean) finds a nonzero subspace for all sufficiently large support sizes. The [dimension bound](../../lean/Conjectures/FourierSignDimension.lean) uses one constant for all spaces and all signs.
* The [address examples](../../lean/Conjectures/FourierSignSharp.lean) have exactly $`4^m`$ frequencies of span dimension $`2^m+m`$ for every $`m`$. These examples match the order of the upper bound.
* The [adaptive bound](../../lean/Conjectures/FourierSignDepth.lean) gives an actual [binary decision tree](../../lean/Conjectures/FourierDepthBasic.lean). Each internal node queries a single parity. Depth takes the larger cost of the two branches.
* The minimum [fixed query count](../../lean/Conjectures/FourierFixedResult.lean) and [fixed-length one-way bit cost](../../lean/Conjectures/FourierFixedDimension.lean) for $`F(x+y)`$ both equal the dimension of the span. The sender may use an arbitrary deterministic encoding.

The [Lean checks](https://github.com/1337isnot1337/solved-conjectures/issues/1635#issuecomment-7884084973) cover the two main theorems, sharpness and these two characterizations. The [review](REVIEW.md) records the source comparisons, the bounded search for earlier solutions, the proof checks and their limits. [Issue 1635](https://github.com/1337isnot1337/solved-conjectures/issues/1635) tracks the research.

Run the [finite checks](check.py) with Python 3.12 and assertions enabled.

```sh
python3 -B check.py
```

The code checks exponent inequalities, sign and trace identities, small Boolean spectra, quotient constructions and probability calculations. The general argument is independent of the computation.
