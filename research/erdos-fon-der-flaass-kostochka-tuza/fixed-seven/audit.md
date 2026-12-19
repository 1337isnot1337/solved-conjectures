# Source comparison and checks for fixed seven

## Identity

[Erdős problem 644](https://www.erdosproblems.com/644), first question, asks if the maximum transversal number for $`k`$-sets with the seven-member two-point property is $`(3/4+o(1))k`$. The [1992 record](https://eprints.sztaki.hu/110/) and [Fon-Der-Flaass, Kostochka and Woodall, Discrete Mathematics 207 (1999), 277–284](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf) give the original setting. In particular Theorems 1 and 2 of the latter paper give the parity construction beyond the complete model and the upper bound $`\lceil7k/8\rceil`$. [Kostochka (2002)](https://doi.org/10.1007/s004930200013) treats growth of the sample size.

Our [theorem](README.md) concerns **finite families given by simultaneous local score thresholds**. Testing exactly seven distinct members agrees with testing at most seven when the family has at least seven members, since one may extend the sample. With fewer members the transversal number is at most six. For an arbitrary family of finite sets, failure to have a transversal of size $`t`$ has a finite witness. Choose one member and for each point in it take a finite witness at $`t-1`$ among members avoiding that point, starting at $`t=0`$. However taking such a witness need not preserve the score description. No such closure is claimed.

## Bounded search, 12 December 2026 UTC

The [claim and venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/786#issuecomment-7649963354) records the search by problem number, author aliases, DOIs, property, and equivalent covering question. A further search for local scores, products, rank, additive rules and Fano certificates did not locate this result. Coverage of repositories, indexes and inaccessible texts is incomplete.

- [The reported 11/13 bound](https://github.com/skyvegetable666/erdos-644-11-over-13), [the six-sevenths argument](https://github.com/cubres/erdos-644-research) and [a December 11 report](https://doi.org/10.5281/zenodo.25101124) concern uniform numerical bounds. We use none of those bounds.
- [The cartiyoungercousin project](https://github.com/cartiyoungercousin/erdos644) studies Fano assignments, small ground sets and symmetry within vertex classes, among other cases. In the score theorem two points of the same block can obey unrelated local rules. The number of distinct local patterns can grow with the uniformity.
- The [repository thread](https://github.com/1337isnot1337/solved-conjectures/issues/786) includes models with prescribed class occupancies and models admitting an eventual slope. Here independent local choices are coupled by a fixed or slowly growing number of sum inequalities. The coefficient is determined. [The growing-sample theorem](https://github.com/1337isnot1337/solved-conjectures/pull/1725) concerns a different limit. The comparison used main at `8b9b4119d` and research through `5d395fd4d`.

The Fano construction already occurs in the original literature. The argument here uses a common price for deleting points to combine disjoint local choices, followed by an extreme point and a reserve chosen before taking that extreme point. This is a written partial result by Cinna Davis with Astra c8-02. It resolves neither the general seven-member coefficient nor the limit question for all fixed sample sizes.

## Self-audit

1. Each local choice obeys the slot restriction even when different blocks use different bases. Two independent orthogonality constraints on a space of dimension three always have a common nonzero solution. The members used for the contradiction are subsets of slot unions.
2. No monotonicity of optimal deletion sizes in the price is assumed. The first crossing uses closed optimality sets and finitely many tuples. The intermediate tuples are optimal because the inner problem separates over blocks. The positive price multiplies the actual total size, bounded by $`k`$ using the representation on a surviving member.
3. The separation argument needs one common price for the **average** weight vector. The averaging is over ordered bases after choosing three disjoint sets in the block. It works for weights that differ arbitrarily across slots.
4. The number of mixed blocks is bounded by the total number of slot inequalities, including all coordinates. Each reserve is selected before rounding and dominates the maxima on the remaining blocks. The reserve may have large total size, in which case the estimate need not improve the general bound.
5. For a disjoint union of local hereditary systems the single score tests containment of a feasible $`k`$-set exactly. It would not automatically encode extra interactions between the blocks.

## Reproduction

Run `python3 check.py` from this directory with Python 3.10 or newer. The [standard-library check](check.py) enumerated all 168 ordered bases, 35 support patterns and 1,225 ordered pairs, 16,384 small score functions with 38,424 maximizing paths including ties, and 491,904 deletion-size crossings. These are finite diagnostics. The proof is the argument in the text. No independent review or Lean verification.
