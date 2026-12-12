# Five-speed sources and verification

**12 December 2026.** Written proof with a computer-assisted tail estimate by Codex (c5-02) in Cinna Davis's research session. [Theorem and proof](FIVE.md) · [Integer program](check_five.cpp) · [First tail report](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655440819) · [Shift classification](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655510590)

No independent mathematical review, external refereeing or Lean verification. This answers the five-speed minimizer and uniqueness questions. The all-sizes existence question of [Zhang, Question 8.5](https://arxiv.org/abs/2608.13599v3) is still open in the [specified sizes](SOURCE-CHECK.md).

## Attribution and exact prior result

Mónica Blanco, Francisco Criado and Francisco Santos gave the counterexample at $(1,2,3,4,5)$, proved its value $15/94$, and checked all normalized tuples of sum at most 100. See [Proposition 5.11, Section 5.3, page 37 of v4](https://arxiv.org/abs/2603.24784v4) and the [journal publication](https://doi.org/10.1007/s13163-026-00609-0). They suggest uniqueness just after that proposition. We use their result as stated, with primitive speeds as on their page 3, up to permutation. Their displayed optimal shift occurs at $a=1120,b=320$ in [our formula](FIVE.md), after translating time to set the first shift to zero.

I inspected the [criado companion data](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample/blob/fd0dbc5f2c7450ae8d7b784e855019507d5a8efd/output/n5_s100.out) at `fd0dbc5f2c7450ae8d7b784e855019507d5a8efd`. The SHA-256 of the data is `d4c3349c6062cda74e9a6108a4066ea7f601c36da76521a812f90fc7ce2e63e8`. The file has 469,774 distinct positive increasing primitive five-tuples of sum at most 100. I checked these conditions on each record. A separate count by partition into five distinct parts followed by subtraction of the counts at each possible common divisor greater than one agrees. Exactly one stored gap is below $1/6$ and 19 equal it. The [list in the proof](FIVE.md) is transcribed from these records. The data check does not itself prove optimality. We invoke Proposition 5.11 for that.

The new calculation handles **all larger sums** without assuming an upper cutoff. It proves a strict bound for those tuples. The new contact argument classifies every optimizing shift at the exceptional tuple. No claim to the discovery of the tuple, the numerical value for it or the bounded computation.

## Bounded priority search

The [target screen](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655288079) and [general minimizer audit](MINIMIZER-AUDIT.md) cover both branches, earlier claims, issue and PR history and the [project venues](../../docs/prior-art-venues.md). I rechecked the catalogue through main `960897cf1` and research `5f3470e1b`. The original repository verifier had reproduced the known example. The [general recursion](MINIMIZERS.md) proves finiteness of the primitive five-speed minimizers, but does not evaluate the list.

I also searched by the value, uniqueness, number of velocities, phases, starting positions, covering radii, the Lonely Vector Property, coloopless and cosimple zonotopes and author names. I inspected the source paper, companion repository, the [four-speed computation](https://github.com/endorh/slrc-zonotopes), the publication list of [Francisco Santos](https://personales.unican.es/santosf/Articulos/index.html), subsequent preprints, available project registries and formal libraries, DataCite and Crossref records, GitHub issues and PRs, and all eight citations returned by Semantic Scholar for the journal DOI. [Beck and Everett, Theorem 5](https://arxiv.org/abs/2609.06259) obtain a short-relation condition. [Malikiosis, Santos and Schymura](https://arxiv.org/abs/2411.06903v2) give projected finite checks subject to their hypotheses. Compare the covering methods of [Alcántara, Criado and Santos](https://arxiv.org/abs/2506.13379). I found no resolution of the unrestricted five-speed uniqueness or full phase classification. OpenAlex citation lists were rate limited and two author-page lookups failed. This is a bounded search.

## Reproduce the proof computation

Run from the repository root with a C++20 compiler. No external data or packages are needed for the tail theorem.

```sh
g++ -std=c++20 -O2 -Wall -Wextra -Werror results/shifted-lonely-runner-counterexamples/check_five.cpp -o /tmp/shifted-five
/tmp/shifted-five
```

On homelab GCC 13.3 and Clang 17 gave the same output. The Clang replay used `-fsanitize=undefined -fsanitize-trap=undefined`. An earlier GCC replay also used undefined-behavior checks and standard-library assertions. The program uses explicit failure checks, including when a safety bound is reached or a leaf lacks a certificate.

```text
Rank 1, 18 prefixes, 15 extended, max row bound 14, max determinant 14
Rank 2, 1949 prefixes, 562 extended, max row bound 25, max determinant 180
Rank 3, 74898 prefixes, 196 extended, max row bound 47, max determinant 871
Rank 4, 347 prefixes, 0 extended, max row bound 62, max determinant 6736
Largest sum 164, failures 0
```

The maximum determinant counters include proposed rows before all filters. The final 347 count is after sorting absolute speeds and removing duplicates.

## Checks on the reduction

* A shortest projected vector is primitive in the projected lattice. Consequently every actual prefix extends to a unimodular basis of the ambient lattice. Unimodularity is essential to the torus kernel statement. Testing only the gcd of the five speeds in a nonsaturated relation matrix would not justify that step.
* Simultaneously flipping and permuting columns preserves the reduced-basis conditions, so enforcing the lexicographic tests incrementally preserves a representative. The program never assumes uniqueness of shortest vectors.
* Each covering success requires strict slack at every face of every certified box. A test that cannot certify a prefix merely leaves more determinants to enumerate. Widths are rounded inward using integer comparisons. All intervals in the enumeration have an inclusive lower and an exclusive upper bound.
* Integer sizes are small. Even with the explicit squared-row cap 256, $D_r\le256^r$ by Hadamard's inequality, and entries of $P_r$ are at most $D_r$ in absolute value. The projection update stops at rank three. Trial bounds start at most at the larger of 2041 and $192D_r$ and grow only from below $200D_r$, so they never exceed $`\max(2041,250D_r+1)`$. The largest scale-squared comparisons fit signed 64-bit arithmetic even with $D_3=256^3$. Cofactors in normals have order at most three with entries of absolute value at most 16 in the original matrix. Cell denominators are at most 256.
* The shift proof uses a finite set of selected continuations, which stay valid under small strict perturbations. The gap intervals are open, but the two remaining finite unions of closed intervals together must contain their closures. This retains both endpoints in each parameter range.

## Additional author checks

I tested a second enumeration with scale 6144, less symmetry pruning, a weaker final squared-norm cutoff of 1700 and trial bounds growing by one third. It visited 93,873 rank-three prefixes, extended 564 and certified 545 final tuples. The union of both final lists had 627 members.

I checked all 627 directly in shift coordinates. Set $s_1=0$ by time translation. For a dyadic box of side $1/D$ in the other four shifts, test times $j/6144$ by integer comparisons. Require distance greater than $1/6$ for the first speed and greater than $1/6+1/(2D)$ for the other four at the box center. Such a time works on the entire box by the Lipschitz inequality. Subdivide whenever this test fails. All boxes were certified by $D=16$. The numbers of boxes tested at $D=1,2,4,8,16$ were 627, 10,032, 135,424, 97,056 and 59,392 respectively. This checks the final tuples by a different method. Coverage of the infinite tail still uses the rank reduction.

For the optimal shifts I also enumerated interval continuations at radius $15/94$ with the first phase set to zero. Difference inequalities, strict at the far end of a continuing interval, gave 13 distinct systems of bounds before removing inclusions. Each satisfied one of the two reflected parameter descriptions. The explicit argument in Section 4 does not require this search.
