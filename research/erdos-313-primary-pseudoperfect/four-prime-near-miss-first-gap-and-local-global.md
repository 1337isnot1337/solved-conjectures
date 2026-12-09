# A local–global obstruction and a complementary first-gap exclusion

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). These are two independent exclusions at the near-miss port (V,h)=(437643206742,1889). They do not exclude every three-prime finish.

## A locally admissible defect has no integer realization

Take the second defect c=121. It is admissible at **every prime**, even with all three candidates required to be local units. Indeed c≡1 modulo 4 and 5, prime 11 is its only prime divisor, and the discriminant h²+4V³≡3 modulo 11 is a nonzero square there. The [complete local test](four-prime-near-miss-local-saturation.md) gives a unit solution at 11 and at every unramified prime. At 2 one may explicitly take a≡3 mod 4, giving j=ha−V≡1, b=(Va+c)/j≡3 and s=(Vab+1)/c≡3 mod 4. In particular all finite congruence versions (including these mod-4 restrictions) have simultaneous solutions by CRT.

Nevertheless **there is no positive integer realization** of this defect. The [divisor inversion](four-prime-near-miss-three-prime-divisor-inversion.md) requires a positive divisor j of V²+121h in the class −V≡1573 mod h. But

    V²+121h = 13463 · 611801 · 1180819 · 19692689,

with four distinct trial-division primes. Their 16 product residues modulo h are

    1,240,1654,270,194,1224,1635,1377,
    1753,1362,1736,1060,62,1657,542,1628.

None is 1573, without even imposing ordering. Thus the obstruction comes from the global positive divisor class, not from any finite congruence at this fixed defect.

## No first gap through 500,000, with no terminal-gap cutoff

Instead of bounding c, let j=ha−V be the first gap, where a is the least of the three prime candidates. The reciprocity reduction gives j≡1 mod 4, and integrality gives j≡1573 mod 1889, hence j=1573+7556k for nonnegative k. Among the 66 values up to 500,000, trial division leaves just these six prime a values. For each, the following are the fully factored terminal norms U²+j, U=Va:

| j | a | Prime factors, with multiplicity |
| ---: | ---: | --- |
| 62021 | 231679867 | 83, 9311, 20287, 83689, 12431407, 53166013, 11855011193 |
| 69577 | 231679871 | 11, 11, 11, 129468397555327, 59658888852093638421473 |
| 92245 | 231679883 | 53, 229, 46073, 7384079, 2489790785553717941583479 |
| 243365 | 231679963 | 37, 47, 15118693999, 391024054371536952934192021 |
| 311369 | 231679999 | 102673, 500501, 1955293, 102316204568848998135997 |
| 386929 | 231680039 | 83, 155719, 1351674402571, 588472036555158976019 |

Factor products were verified and every factor above 997 was checked by recursive full-factorization Pocklington tests, as in the [certified factor code](four-prime-near-miss-three-prime-divisor-inversion.md). The factor finder for the second row used GNU factor after the bounded Brent search stalled; its output was independently certified. Among the 224 total positive divisors of the six norms, none satisfies both c²≤U²+j and c≡−U mod j. These are necessary for a sorted two-prime finish, since complementary divisors give the two terminal candidates and c corresponds to the smaller one. Therefore no sorted three-prime finish exists with first gap j≤500,000, regardless of terminal gap size. This complements rather than enlarges the earlier bound on c.

To replay, for each table row verify the product against (Va)²+j, certify each prime factor using the linked proof routine, and then enumerate exponent combinations 0 through each displayed multiplicity. Check the last two conditions on each product. The full unresolved range is first gap j>500,000 and terminal gap c>400,001.
