# Source and proof audit

## Exact scope

[Erdős and Graham (1980), printed p. 59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=55) use a strict cutoff for fixed $k$. Theorem 1 answers this for every fixed positive **integer** $k$, including all arithmetic classes of sufficiently large targets. For $k\ge2$ the answer in the divisible case changes with the endpoint convention. The problem in [Bloom's collection, number 361](https://www.erdosproblems.com/361) uses an inclusive cutoff with general real $c$. We do not claim the entire real-parameter problem.

[Matijasevick, *Forbidden subset sums in a linear range*, arXiv:2611.17205v1, Section 9](https://arxiv.org/pdf/2611.17205v1#page=15) asks about convergence within a least-nondivisor class in Problem 9.1. Corollary 3 exhibits a class with exactly two different limits in an interval of ratios. Theorem 4 gives an exact result in further prime classes. Corollary 5 characterizes sharpness. The [companion, Theorem A](RANGE.md), solves Problem 9.2 including the strict cases and the original summand bound. For Problem 9.3, Section 7 of the main proof gives a finite description near each reciprocal integer, and Theorem B of the companion supplies an explicit formula throughout both outer ranges. These are consequences within one result package.

[Issue 1412](https://github.com/1337isnot1337/solved-conjectures/issues/1412) records the research. OpenAI Codex developed and self-checked the argument for Cinna Davis’s project on 11 December 2026.

## Antecedents and dependencies

- [Alon (1987), Corollary 2.6](https://web.math.princeton.edu/~nalon/PDFS/Publications/Subset%20sums.pdf#page=5) proved the asymptotic at $t=2N$ and gave the lower bound $`\lceil N/3\rceil+1`$. Our Theorem 1 proves eventual equality. The progression transfer goes back to Alon's Proposition 2.5. We use it in the manner of Matijasevick, Lemma 2.2, with small elements removed as in [ChanTinPing's lower-envelope manuscript, Lemma 2.1](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). Only qualitative Roth is needed for the transfer.
- [Lev, *Structure Theorem for Multiple Addition and the Frobenius Problem*, Theorem 1](https://doi.org/10.1006/jnth.1996.0065) lower-bounds each successive growth increment. The set in our application has $m+1$ elements, contains zero and its maximum, and has gcd one after division. We use the successive increments, since the slack specifically at doubling matters.
- [Jin, *Freiman’s inverse problem with small doubling property*](https://doi.org/10.1016/j.aim.2007.06.002), [author's version, Theorem 1.4](https://jinr.people.charleston.edu/research/3k-3long.pdf), applies at $`|2S|=3|S|-3+b'`$ for $`0\le b'\le\epsilon |S|`$ and sufficiently large $|S|$. Its bi-arithmetic progression consists of two progressions of common difference, with the three component sumsets disjoint. We use disjointness of the progressions and their combined length. We do not assume that both have a positive limiting length.
- [Our earlier Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md) is the written dependency for the off-critical case $q\le k$. The residue construction is due to Alon and Freiman, as discussed by [Conlon, Fox and Pham before Theorem 1.7](https://arxiv.org/pdf/2104.14766v1#page=7). Their exact theorem for large targets starts above the fixed-ratio range.
- Mixed progressions appeared in the [forum discussion](https://www.erdosproblems.com/forum/thread/361) and the [Omega inverse-range note](https://github.com/the-omega-institute/trureturing/blob/dev/Library/ArithUnits/matijasevick2026forbiddensubsets.md). The latter gives sharp examples when $q$ or $q+1$ is prime. See also the prior density bounds of [Song et al.](https://doi.org/10.5281/zenodo.24368074). Our use of these examples requires matching upper bounds and a proof of the converse in Corollary 5.
- [Henriksson, version 1.1 of 8 December](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/219df9cc8dd0cfd1461c825643b48ac1f3aa37dc/erdos-361/Erdos-361-forbidden-subset-sums.pdf) gives an exact exponential recurrence and a variational leading term with uniform periodic approximations. [The lower-envelope manuscript, Theorem 1.1](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) computes the global lower envelope. Irregularity, global envelopes and the existence of finite algorithms are prior work. The new issue here is an explicit eventual formula and the separation of limits with the **same** least nondivisor.

## Bounded novelty check

The [contemporaneous venue audit of the same problem](https://github.com/1337isnot1337/solved-conjectures/blob/3cc697bdc41d0540debb71d9f973c344237a381e/research/erdos-361/REVIEW.md) documents the two branches, issue and PR records, formal libraries and individual searches. That screen included the exact integer cutoffs and arithmetic limit questions. I checked the primary texts again and refreshed the issue, forum, arXiv, DataCite, Palomar, Hexagon, formal-conjectures, Omega and cross-project screens for this work. Additional searches included the $2N$ problem, integer $t/k$, least nondivisors, mixed constructions, Problems 9.1 and 9.2, Jin and Lev. The [Grand Challenge programme record](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0361/) and [KitaKen1's formal result](https://github.com/KitaKen1/erdos-361-asymptotic) have different scope. The refresh found no additional Semantic Scholar citations. OpenAlex rate-limited the repeat and direct X search was unavailable. Index-only screens can miss work under other names. I found no previous matching theorem. A bounded search cannot establish priority.

## Inverse range and limit sets

The range supplement uses the same sources and the Apéry windows in [the lower-envelope paper, Lemma 4.1 and equation (6.3)](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). We use their Lemma 2.2 for the complementary limit set. The interval choices giving $B(x)$ are their constructions in the other normalization. See [Kneser's theorem, for example Klopsch–Lev, Section 3](https://arxiv.org/pdf/0911.2966) for addition in finite groups, and [Lev, Theorem 10(i)](https://arxiv.org/pdf/2110.03554v2#page=6) for repeated sums after translating an interval and dividing by the gcd of differences. These are published ingredients. The paired prefix supports, exclusion of the exceptional three classes and the resulting prime optimization are the new steps.

I checked the exact constants in Proposition 3.1 and the quantifiers in Theorem 1.2 against the arXiv source. The $s$-dependent assertion explicitly handles the other possible reading for prime powers at least eight. I repeated the search for statements about optimal constants, next primes, the composite cases and limit sets, including the source-linked forums, DataCite and GitHub work in the venue list. I found the earlier prime sharpness argument and asymptotic results above and no matching determination of all the constants.

## Verification and limitations

I rechecked the following issues in particular.

1. The transfer replaces **two** equal terms by one centered pair and preserves the total. Semigroup closure is used only before returning to the original set for the exact counts.
2. The reflection argument needs $JX\ge t/g$. The bounded-ratio condition supplies this after $m\ge N/r-o(N)$. The $j=2$ increment is unsaturated, so the surplus in Jin's theorem is nonnegative and sublinear. The case $g=r$ is separate.
3. The singleton component in a two-progression container, the case of difference one, and a component of vanishing relative size are allowed. The exact counting device subtracts distinct missing multiples and handles equality with the target separately.
4. The restricted sum bound counts only distinct pairs and allows an unused midpoint. In the reflected part, a nonpositive threshold requires the empty prefix. The strict cutoff has $z=k$ in the fully divisible case, whereas the inclusive cutoff has $z=0$.
5. The neighborhood assertion follows by contradiction along a sequence with ratios converging to the center. The prime-class interpolation uses the different density $`(2k-x)/(k(k+1))`$. The two displayed progressions in Corollary 3 have the same least nondivisor. In Corollary 5 one has to allow this nondivisor to increase upon multiplication by $T$.

Run `python3 check.py` in this directory. The standard-library program checked 3,005 surplus optimizations, 13,470 instances of the restricted-sum assertion and 1,105 construction or progression calculations. It also enumerated all subsets for cutoffs 8 through 19, collecting the exact maxima for 46 fully divisible integer-cutoff cases. In 31 of these small cases the answer **exceeds** the eventual formula, including $F(14,30)=7$ versus six. For $F(19,40)$ both give eight. The output lists all differences. None of these computations is used to justify an asymptotic inference.

For the companion, the same verifier compared the proposed obstruction to all two-class cyclic choices in 148 parameter tests at prime powers 8 through 128. It checked 6,645 generating triples with doubling at most five in orders twice the parameter minus one or two, for integer parameters 8 through 50. It computes which permitted target residues are still missing after the stated folds, verifies they can be reached in one further fold, and checks the stronger parity exclusion at even orders. These tests supplement the proof and do not check arbitrary finite quotients.

Additional checks on the range proof covered the following points.

- For the window residue set the first representative in each occupied class is counted exactly once. In the second quotient the two supports are counted separately, even when they overlap. Quotienting by a period is done before applying an aperiodic sum bound.
- The leftover three-class case splits according to parity of the modulus. A target residue may be reached cheaply without yet reaching the target integer. The supply of small multiples handles the remaining positive difference.
- The translated interval theorem uses $m-2$ in its division step. The fold count is rounded to a multiple of the difference gcd, and the large-minimum case permits the limiting minimum to equal one half.
- The inverse theorem can have $q(sT)>q(s)$. In the limit formula the least nondivisor of the actual target is used instead. The fixed-$`s`$ optimization need only consider primes not dividing $s$.

## Extending the range of limit sets

[Issue 1512](https://github.com/1337isnot1337/solved-conjectures/issues/1512) tracks the remaining part of Problem 9.3. The [gap proof](GAPS.md) extends Theorem B through the ratios from 7 to 23. It uses the same sources as the range proof, plus the repeated-sum endpoint estimate of ChanTinPing, Lemma 4.4. I rechecked the source versions, the venue results above, both branch catalogues and the issue records. The formal statement of the problem, the known envelope calculations and the variational formula do not give this finite list of limits. I found no matching prior determination in these bounded searches.

For this extension I checked that lowering the extra threshold leaves every full copy in the Apéry inequality intact, that a prefix gcd failing to divide the target leaves enough multiples to finish a representation, and that the two different gaps used to estimate the remaining mass each give valid upper bounds. The numerical screen by itself was insufficient for narrow regions in two parameters. [The exact certificate](gaps.py) uses integer enumeration and rational arithmetic. Each terminal rectangle requires one common convex bound at all four corners. Running `python3 gaps.py` from this directory passed 117 rectangles and 129 residue cases. The proof addresses only the stated ranges and does not settle Problem 9.3 throughout the central interval.

The [sixth-band supplement](SIX.md) gives the same formula down to $x=6$. It uses the same references and their precise scope above, with additional arguments to control stabilizers for sums of two different prefix supports. I checked separately that an order-13 exception is addressed before using sixfold coverage for other moduli, that a deleted summand supplies an entire period, and that the extra class at larger cutoffs can add at most a third of the missing-multiple allowance. The [certificate](six.py) tests ten additional rational rectangles, eight mixed-window cases, the cyclic supports, the endpoints of the excluded bands and the final covering by open intervals.

The [fifth-band supplement](FIVE.md) covers every ratio $5\le x\le6$. It uses [ChanTinPing's crossing and adjustable modulus, supplement S2](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=6). That argument gives the envelope with an error depending on the least nondivisor. Here the least nondivisor can stay bounded. The extra term from three classes modulo thirteen can exceed the envelope even when both seven and eleven divide the target. I checked that the small-support proof only uses fivefold coverage after establishing it, that replacing one summand by a paired sum preserves the target obstruction upon quotienting, and that class minima at the crossing bound both smaller and larger cutoffs. Running `python3 five.py` passed seven rational rectangles, 25 support cases, 215 mixed bounds, the endpoint comparisons and extra-class checks.

The 11 December refresh covered the problem, forum, source version, DataCite, Palomar, Hexagon, arXiv, Semantic Scholar, GitHub issues and repositories and the registry screens above. The source is still v1. The lower-envelope repository is unchanged at `a38a1eef97de`. The Omega tree response was truncated so I checked its relevant note directly against the saved text. OpenAlex again returned HTTP 429 and X returned a client page. I found no prior matching limit-set classification in this search.
## Fourth band

The [fourth-band supplement](FOUR.md) uses [ChanTinPing's supplement S3](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=8) for the crossing, the two- and three-layer weights, the last gap and the endpoint arguments. The global lower limit through a quarter is prior work. We have to handle projections at bounded orders that can give a positive error there. Section 5 proves a separate gap by interval bounds on the support sizes, including possible periodic sums. Section 6 justifies the final rows at bounded least nondivisor. The two exceptional supports require checking new classes on extending the cutoff.

In the proof audit I restricted (3) of the fifth-band paper to orders in which the support omits the target residue. This is the hypothesis needed to exclude periods of index dividing the target. Every use is in an obstructing sum and at least one full support is retained even after a replacement. This correction leaves the fifth-band theorem unchanged. I also checked the order-eleven four-class case in the fourth-band argument, the order-nine case when multiples are sparse, the restriction to active summands in the interval test, budget equality and the inclusive zero endpoint of a box.

Run the following commands in this directory.

```sh
python3 four.py
work=$(mktemp -d)
c++ -O2 -std=c++17 four-windows.cpp -o "$work/four-windows"
"$work/four-windows"
```

[The first program](four.py) checked three rectangles, 52 support and target pairs, 26 weighted row endpoints and the scalar comparisons. [The second](four-windows.cpp) discharged 54 intervals using 20,820 boxes. A separate build with undefined-behavior sanitization, library assertions and immediate failure on a sanitizer error gave the same output. These computations are parts of a written proof, with their assumptions and interpretation given in Sections 1–7.

A new source and registry check on 11 December found no additional matching limit-set theorem. OpenAlex again rate-limited the repeat and X returned its client page.

## Small nondivisors in the third band

The [next argument](THREE.md) uses ChanTinPing's endpoint inequality, complementary identity and residue counts. We derive threefold coverage at the lower bounds for five and seven by controlling the possible periods. A test of sums with both long and short prefixes uses additional capacity constraints at finite orders, including the effect of a period of index seven.

Run `python3 three.py` with assertions enabled in this directory. The [checker](three.py) verifies the list of nine possible order and size pairs, the required support enumerations, the two prime-order inequalities and the rectangle covers. It used 158 terminal rectangles at five and 2,019 at seven. I checked the scale of the holes for multiples at a shorter cutoff, the two kinds of periods in the support test, its tail beyond order 99 and trimming when the budget is sharp. These checks and the proof are by the same author.

## The crossing at 79/280

[The first middle crossing](MIDDLE.md) uses the earlier lower envelope, constructions, crossing reduction and upper-point intervals of [ChanTinPing, supplement S4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=12). That proof gives the limit as the least nondivisor tends to infinity. The new conclusion holds on all multiples of 420. We also obtain the threefold residue reduction at the next two crossings from S5 and S6. The next proof analyzes the distribution of the elements at those cuts.

Run `python3 middle.py` and `python3 middle-windows.py` with assertions enabled in this directory. [The first](middle.py) uses [integer linear inequalities](linear.py). It checks 263 ordinary cases and 33 additional cases at the first crossing. At each later crossing it checks 192 ordinary cases and 23 additional ones including the reductions and exceptional supports in Sections 2–4. A separate C++ enumeration in the proof development gave the same 263 ordinary pairs up to unit scaling. [The second program](middle-windows.py) certified 53 intervals and 437 boxes. Neither published checker depends on a numerical optimization library.

**Correction of 12 December.** In the initial version of Section 6, substituting into $3R+T\le a$ gives $2w>3-a-v$, and the five-term combination gives $\rho'\le5a/11+v$. The original uses with $v>0$ were invalid. Five additional intervals in Section 5 cover the range through $C/3$ directly, so Section 6 now only uses the inequalities with $v=0$. This leaves the stated limit unchanged.

I checked the sparse branch at equality of the half cutoff, the movement of zero in the support normalization, and the period when the fully occupied cosets omit zero at order eight. A separate argument in Section 2 rules out that last possibility. I also checked the comparison of deficits across the two cutoffs, the active indices in the interval check, and the assumptions needed for the last two layers of S4. This is a self-audit.

## The crossings at 921/3080 and 67/220

[The proof through one third](TRANSITIONS.md) uses the constructions, lower envelope, choice of crossings, adjustable modulus and final two- and three-layer arguments from [ChanTinPing, supplement S5 and S6](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=15). We give the extensions to arbitrary multiples of 420, including bounded orders. We use the exceptional supports from the preceding proof, control small members by interval enclosures and exclude obstructions to the gap and the earliest mass by using a fifth summand in dense windows. The limit in the case of a growing least nondivisor was already known.

Run `python3 transitions.py` with assertions enabled and `c++ -O2 -std=c++17 transitions.cpp -o transitions` followed by `./transitions`. The [arithmetic checks](transitions.py) include 820 support and target pairs modulo eleven, endpoint inequalities and the four vertices in the last interval calculation. The [interval proof](transitions.cpp) covered 397 intervals, including 75 already covered by earlier gaps, and 91,012 boxes. The optimized run and a build with undefined-behavior checks and standard library assertions agreed.

I checked the order of the threshold trims, the use of earlier gaps and their inverse dilates, the sizes of the two window deficits for even and odd orders, and the case where the full support reaches the target but a shorter support does not. The proof keeps the contribution of the third layer in (9) and uses a separate argument at the upper end of the range of (10). This is a self-audit.

The [continuing problem](https://github.com/1337isnot1337/solved-conjectures/issues/1512) still includes the part strictly between one third and one half and its reflection.

No effective threshold, independent review, external refereeing or Lean verification is claimed. The [temporary review waiver](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies.
