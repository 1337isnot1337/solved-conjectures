# Exploratory calculations, 12 December 2026

Unfinished research by Cinna Davis and OpenAI Codex, Astra25 codex8-5. These are working notes and experiments, with no new resolution claim, independent review or Lean verification. The proof packages and their own checkers are separate.

## Square-mean bases and auxiliary calculations

For [Erdős 1192](https://github.com/1337isnot1337/solved-conjectures/issues/802), see [the obstruction to adaptive ordering](../erdos-1192-square-mean-bases/ADAPTIVE.md) and the [mixed-curve setup](../erdos-1192-square-mean-bases/MIXED-CURVES.md). The earlier loose draft of the ordering argument is superseded by that proof.

The scripts below are exploratory linear algebra over the field with 1009 elements. Run them from this directory using Python 3 with NumPy and python-flint. The sample seed is 1192.

- [mix.py](mix.py) builds monomial features and looks for combinations affine along a sampled parameter by subtracting the interpolant through 0 and 1.
- [project.py](project.py) tests a projected family. [latent.py](latent.py) adds coordinates and filters cubic radial directions. Both import the local mix module.
- [trop3.py](trop3.py) enumerates signed binary ray configurations in three dimensions and evaluates a determinant sum against one fixed test vector. [t3data.py](t3data.py) retains the alternate output selection used in scratch. This experiment uses only the Python standard library.

The kernels are sample kernels. Their dimensions and the residual test require symbolic verification. The determinant sum alone does not establish an algebraic degree formula.

## Site-centered distances

[logdisk.py](logdisk.py) samples four radial distributions, the chord length at a random angle and a logarithmic expression using an admissible half-angle. It uses Python's standard library. This calculation did not establish a uniform sign. It is separate from the [active bisector proof](../erdos-site-centered-pinned-distances/CONE-EXPANSION.md).

## Factorial divisibility

For [Erdős 727](https://github.com/1337isnot1337/solved-conjectures/issues/1196), I checked the [1975 question on p. 90](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf#page=8) and the related [1980 questions on pp. 75–76](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=71). The target is divisibility of (2n)! by the square of (n+k)! for infinitely many n for every fixed k. Here are two links to the older problems.

- With t = n+k, the even factors from 2n+1 to 2t supply the backward product ending at t in the central binomial coefficient at t. This would give [396](https://www.erdosproblems.com/396) by taking k equal to the requested number of factors.
- For a starting point s+1 in [389](https://www.erdosproblems.com/389), choose 2k at least s and t greater than s. The quotient of the next block by the first block of length t−s is s! (2t−s)! divided by the square of t!. The factorial divisibility at n makes it integral.

The [relative carry estimate](../erdos-727-factorial-divisibility/relative-carries.md) already shows what a positive logarithmic mass of sufficiently smooth blocks would imply. [Balog and Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) supply sparse strings. The [joint Dickman theorem](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) treats two sites. [McNamara's counterexample](https://arxiv.org/abs/2312.08544) precludes relying on stability alone for longer blocks. The [conditional argument under Hypothesis H](https://github.com/benthecarman/erdos-389-396-hypothesis-h/blob/e16ea877bb29654c3a0b05621089cc9612159905/PAPER_389_396.md) is relevant to the governor-run approach.

Three unfinished approaches had the following obstacles.

1. In the [polynomial family](../erdos-727-factorial-divisibility/polynomial-parameter-carries.md), local control through a constant times the parameter leaves large prime factors. In the [polynomial division test](../erdos-727-factorial-divisibility/cyclotomic-tails.md), a remainder of degree r at level h is small compared with the h-th power of a prime of scale y to the power a when r is below ha. To extend this argument uniformly to every a greater than one, a sufficient target would be a negative remainder of degree at most h. For a monic factor M of F+j such a remainder R must have M dividing R+j. Unless R equals −j, this forces the degree of R to be at least the degree of M. I found no simultaneous family meeting these conditions.
2. Replacing a one-site carry average by a joint law would require a new input. A digit phase at a prime q dividing m comes from the fractional part of m divided by a power of q. For fixed dilation d and the same large q, the new phase is d times the old phase modulo one. A half-interval test on a second phase therefore cannot just be inserted as another stable weight. Tracking rational frequencies would formally permit division by d, but this creates new frequencies with growing denominators in the entropy argument. I did not obtain a uniform estimate there.
3. Forcing many small factors by a Chinese remainder calculation across all shifts runs out of range when the product of the prescribed moduli exceeds the sampling interval. Low-order moment information about these factors did not give a lower bound for the simultaneous smoothness event. No positive mass theorem or all-length construction was obtained.

The scope check included the problem pages and forums, both repository branches and issue records, the [prior-art venues](../../docs/prior-art-venues.md), formal libraries, arXiv and subsequent work. Some direct queries were rate-limited or unavailable, including OpenAlex and some archive views. Indexed searches were used where possible. This is a bounded screen. The arbitrary-length claim has been [released](https://github.com/1337isnot1337/solved-conjectures/issues/1196#issuecomment-7657592985).

## Sample observations and helper sources

For the fixed seed, the mixed-feature scan had nullity 46 at each of degrees 3, 4 and 5. In the seven projected tests the first six nullities were 35 and the last was 46. None of the eight two-coordinate latent tests returned a nonradial cubic after the subtraction in the script. These are numerical observations over the chosen finite field and sampled rows. In particular, a zero count on the basis tested here does not settle the unrestricted construction problem.

The [helper archive](archive/README.md) preserves the source queries and working scripts without their data or checkout state.
