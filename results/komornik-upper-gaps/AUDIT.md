# Source and proof audit for Komornik’s upper gaps

Author check on 12 December 2026. The [written proof](square-pisot.md) is a partial result. No independent mathematical review, external referee report or Lean verification is claimed. The [owner’s review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission.

## Target and attribution

[Akiyama and Komornik, version 1, p. 14, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14) ask about the upper limit of consecutive binary gaps for every non-Pisot base strictly between one and the golden ratio. Their reference 24 and [Feng, p. 183](https://ems.press/content/serial-article-files/32096?nt=1#page=3) attribute this question to Komornik’s 2002 chapter. The chapter itself was not inspected.

[Feng, Theorem 1.4](https://doi.org/10.4171/JEMS/587) handles the open range up to the square root of the alphabet size when the square of the base is non-Pisot. Other results giving arbitrarily small gaps or density for a signed alphabet do not give the asserted upper limit for the nonnegative alphabet. The case treated here uses the two copies of the same Pisot spectrum at incommensurable scales over its number field.

## Checks of the argument

1. The equality between the full digit spectrum and the sum of its low and high parts is exact, including when expansions are nonunique. For the field case a common positive integer clears the denominator. All nondistinguished coordinates of differences are then bounded uniformly.
2. The phases include every scale, which is important for nonunits. Each finite set of characters has frequencies in the base field. A vanishing joint frequency would put the scale in that field unless both frequencies vanish. This proves the product closure for the projected lines.
3. At a fixed phase the box for high parts has size independent of the observation interval. Choosing a scale larger than that interval leaves only a uniformly bounded number of lattice labels in the box. Allowing arbitrary membership of boundary labels still gives a uniform finite bound on the number of possible patterns. Minimal invariant sets therefore meet one common finite fiber and are finite in number.
4. In each minimal set the compact error set covers a unit interval by finitely many translates. Its interior gives room to hit it with a fixed finite number of low digits. This number is chosen before taking the limit of putative large gaps. Both high parts go to infinity, allowing every fixed compensating translation. Multiplication by the fixed scale preserves convergence of the error to zero.

Run `python3 -I -B results/komornik-upper-gaps/check-squares.py` from the repository root. For each of three examples it constructs rational enclosures for finite digit sums. If an unknown sum lies in $`[a,b]`$, its radius-$`1/8`$ neighborhood contains $`[b-1/8,a+1/8]`$. The script verifies coverage of $`[16,24]`$ by those smaller intervals. This only illustrates the theorem.

## Prior work and limits

The [research record](https://github.com/1337isnot1337/solved-conjectures/blob/c2bdc1866a1fd584de198f112c17340a9265bbe5/research/komornik-upper-gaps/square-pisot.md), [initial search](https://github.com/1337isnot1337/solved-conjectures/issues/1759) and [check receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1759#issuecomment-7648994873) distinguish the older neighborhood-of-one result, the lower-limit question and the restriction on squares. The search included citing literature for Feng and Akiyama–Komornik, the problem forum, publication and proof databases, formal libraries and the project’s listed venues. Some citation requests were rate limited and two catalogue paths returned no record.

A repeat search for Pisot square roots, upper limits of gaps, digit spectra and sums of scaled Pisot spectra did not find the stated dichotomy in the literature, either repository catalogue or the pending integration [#1695](https://github.com/1337isnot1337/solved-conjectures/pull/1695). This is a bounded priority check. [Issue #1759](https://github.com/1337isnot1337/solved-conjectures/issues/1759) remains open above the square root of two.

## Extension for almost every base

The [second proof](sparse-remainders.md) concerns almost every **base** and hence every interior point for each qualifying base. [Sidorov, Theorem 1.4](https://arxiv.org/pdf/math/0209247#page=3) treats almost every point for each fixed base. [Dajani and Jiang, Conjecture 1.2](https://doi.org/10.4064/aa170323-16-2) records the pointwise gap question. [Baker, Theorem 2.4](https://arxiv.org/pdf/1212.1349v2#page=4) supplies the expansion consequence. The [continuation search](https://github.com/1337isnot1337/solved-conjectures/issues/1759#issuecomment-7649559138) and searches by these quantifiers, the endpoint, signed expansions and gaps found no earlier resolution in this interval. The same limitations on coverage apply.

1. The first supremum is over interior gaps of **finite** digit sets. This handles both ends, including when the middle of a finite set is past the first missing power. The number of preliminary centering digits may vary up to a fixed bound. Reserving that many places in advance keeps the distance between the two empty intervals bounded away from zero and below their lengths.
2. The length-four block has exactly three trailing zeros. Its first step gives absolute remainder at most $`c/q^2`$ precisely because of the inequality $`q^3(q-1)\le2`$. At fixed digits the parameter derivative grows even across these forced steps.
3. Each surviving parameter interval has a fixed sign. The outer branch can give two children only at the cost of removing a definite fraction of the old width. With at most one outer child the two possible lengths give $`1/q+1/q^4\lt1`$. These are the two separate contractions in the covering argument. A countable union gives measure zero without requiring a common dimension bound.

The [checked research version](https://github.com/1337isnot1337/solved-conjectures/blob/561f8938f679798f0802732517a643419366bb01/research/komornik-upper-gaps/sparse-remainders.md) includes [five exact finite examples](check-sparse.py). These verify both signs, the derivative estimates, simultaneous control of the two binary remainders and a nonzero error below $`1/50`$. They make no assertion of infinitely many small errors at those particular bases.
