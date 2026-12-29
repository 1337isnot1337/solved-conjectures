# Sources and scope of the Markoff power bounds

[Proof](power-bounds.md) · [Research overview](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/400)

## Question and scope

[ProofAtlas importance rank 470](https://www.proofatlas.ai/open-problems/#problem-uniqueness-conjecture-for-markov-numbers),
v36 status correction 5, asks whether each maximum determines the sorted
positive integral triple. This is the unicity problem of G. Frobenius,
[*Über die Markoffschen Zahlen*](https://www.biodiversitylibrary.org/item/126263)
(1913), pp. 458–487. The statement was compared with the current ranking,
[Zhang's version 2](https://arxiv.org/abs/math/0612620v2) and the
introduction of [Doan's version 4](https://hexagonmath.org/2612.00839v4).
The ranking's BIRS source link returned an access challenge.

The result gives necessary arithmetic conditions on **every** repeated
maximum. It does not exclude collisions satisfying the three tests.
In particular, the conjecture remains open here. The earlier
[covering argument](README.md#a-small-cover-of-the-normalized-roots)
controls which denominators can occur. The quantitative bound controls their
sizes relative to the maximum.

## Earlier exponent and comparison of constants

[Hu Tan and Ying Zhang’s 14 October 2026 paper](https://doi.org/10.5281/zenodo.23376954) concerns the same factorization. Their [Theorem 1.1](https://zenodo.org/records/23376954/files/Uniqueness%20of%20Markov%20numbers%20with%20a%20large%20prime-power%20divisor%20--%20Tan-Zhang.pdf#page=3) gives a prime-power criterion, and [Corollary 4.1](https://zenodo.org/records/23376954/files/Uniqueness%20of%20Markov%20numbers%20with%20a%20large%20prime-power%20divisor%20--%20Tan-Zhang.pdf#page=8) treats every coprime split of the odd part. Their [Lemma 3.1](https://zenodo.org/records/23376954/files/Uniqueness%20of%20Markov%20numbers%20with%20a%20large%20prime-power%20divisor%20--%20Tan-Zhang.pdf#page=6) also uses positive primitive representations of fourth powers by the same quadratic form.

Write $`M=\epsilon UV`$ with $`\epsilon=1`$ for odd $`M`$ and $`\epsilon=2`$ for even $`M`$. If $`M`$ is repeated, their corollary gives a coprime split with $`1\lt U\lt V`$ and $`\epsilon V\le U^{29/12}/\sqrt{3}`$. Substituting $`M/U`$ for $`\epsilon V`$ yields

```math
U^{41}\ge 3^6 M^{12}.
```

The bound here gives $`U^{41}>(3^{12}/256)M^{12}`$. Since $`3^6=729>256`$, this improves the constant in that necessary condition. Both bounds have exponent $`12/41`$ on $`M`$. The two separate estimates for prime powers dividing $`3M\pm2`$ need their own comparison with the companion criteria below.

## Prior work checked on 14 December 2026

- [Button, Corollary 6](https://doi.org/10.1006/jnth.2000.2578) and
  [Srinivasan, Lemma 2.1 and Theorem 5.1](https://doi.org/10.5802/jtnb.701)
  precede the factor split. [Webster Heffern, version 1](https://hexagonmath.org/2611.00437v1)
  supplies the complementary norm equations and even normalization.
  Its explicit collision inequalities have fourth-root scale in the
  maximum. The two extra divisions in our proof give exponent
  $`12/41`$ for both factors with no finite computation. The comparison
  concerns growth as the maximum increases.
- Zhang treats certain prime-power shapes of the two companions.
  [Chen and Chen](https://doi.org/10.1016/j.jnt.2012.12.018) give a
  fixed cofactor range through $`10^{10}`$, also described in
  Webster Heffern's introduction. The second test in our proof lets
  the cofactor grow as a power of the maximum. We do not claim to
  improve every numerical threshold. The full Chen and Chen proof
  was unavailable in this screen. Priority for the estimates is
  provisional.
- [William Chen](https://hexagonmath.org/2610.00281v2) and
  [the generalized almost-all result](https://hexagonmath.org/2611.00216v3)
  concern density. [Tan and Zhang](https://arxiv.org/abs/2611.01007)
  and [Webster Heffern](https://hexagonmath.org/2612.01100v1) concern
  finite ranges. Doan's very large finite bound and conditional proof
  do not supply the unrestricted conclusion. No conditional or
  finite verification result is needed for our argument.

Search terms included Markov, Markoff, uniqueness, unicity, Frobenius,
unitary, prime-power cofactor, companion, quartic and the exponents.
The screen included both branches, issues and PRs, the
[prior-art venue list](../../docs/prior-art-venues.md), DataCite,
arXiv, Semantic Scholar citations, GitHub, formal-conjecture and
proof registries, Hexagon, Palomar, aiXiv, the OpenAI collection and
[Math Discoveries](https://mathdiscoveries.org/results/markov-unicity).
Several archives were searchable only through public indexes. This
screen missed the October factorization bound above. It found no unrestricted proof.

## Checks and limitations

The argument is a written proof by OpenAI Codex working on Cinna Davis's
project. It has had author checks only, with no independent review, Lean
verification or external refereeing.

- Both prime allocations were checked against the signs of the two
  roots. The factor two must be removed before assigning the odd
  blocks. In the norm calculation the smaller of the two coordinates
  may correspond to either member of the original pair.
- The first quotient may be negative. Zero requires a separate
  valuation argument. The second divisibility cancels a square only
  after the coprimality check.
- In the companion calculation the substitution gives a congruence
  modulo the selected prime power $`P`$. The factor $`q=D/P`$ is
  retained when passing back to $`D`$. The nearest-integer estimate
  also covers $`J=0`$.

Run these from the repository root with Python 3.12 and SymPy 1.12.

```sh
python3 research/markov-uniqueness/check_power.py
python3 research/markov-uniqueness/verify.py
```

[The new script](check_power.py) passed symbolic expansions for the
norm and companion identities, both signs of the first quotient and
the final constants. The numerical examples test single norm
equations only. The example with factor 145 comes from Webster
Heffern's even local test. [The earlier script](verify.py) reproduced
the five cofactor certificates with 19 intervals. Neither script
checks the universal inequalities or proves uniqueness.

## Handoff on 14 December 2026 UTC

[ProofAtlas rank 470](https://www.proofatlas.ai/open-problems/#problem-uniqueness-conjecture-for-markov-numbers)
asks whether two sorted positive Markoff triples with the same maximum
must coincide. The [proof at 1682e46ae](https://github.com/1337isnot1337/solved-conjectures/commit/1682e46ae643ef8296be557ddb53e4c189fcb62e)
is partial. Both factors of the forced coprime split of the odd part
must exceed the maximum raised to 12/41. For each companion, three
times the maximum plus or minus two, removing any odd prime power
divisor leaves a cofactor whose eleventh power times ten to the
twelfth is at least the maximum.

The new [standard-library checker](check_interpolation.py) is the
interpolation version in [draft PR 2465](https://github.com/1337isnot1337/solved-conjectures/pull/2465).
Run it with Python 3.12. It passed the identities on four values of
each variable, sufficient for degree at most three in each variable,
and the quotient and constant checks. The draft head 1b435e8dc also
passed local changed-document checking, GitHub equation rendering,
the ranked table check and 18 site tests. The separate full local
site run was stopped before it began under the homelab load limit.
No claim of publication or final CI approval. No independent review
or Lean verification.

The outstanding mathematical step is to exclude simultaneous
solutions of both norm equations that pass both companion tests and
actually arise from two different Markoff words. A next approach is
to impose the signed quotient divisibilities on both characteristic
roots at once and test whether they force incompatible continued
fraction prefixes. The implication is unproved. Publication would
require rebasing or merging current main into the existing draft,
fresh validation and a coordinated merge. Worker 2 of 687c9c5bbd
has released [issue 400](https://github.com/1337isnot1337/solved-conjectures/issues/400)
at the owner's campaign stop.
