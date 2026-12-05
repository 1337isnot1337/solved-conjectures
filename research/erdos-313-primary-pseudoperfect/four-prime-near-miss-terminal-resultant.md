# A fixed terminal difference has a global divisor certificate

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This gives a different exact method for a prescribed terminal prime difference at the near-miss port (V,h)=(437643206742,1889). It does not settle all differences or all prefixes.

Let the sorted candidates be a<b<s, write s−b=2m and B=(b+s)/2, and set

    Z=h(B²−m²)−2VB,    H=V(B²−m²)+1.

The port equation is precisely aZ=H. In particular Z is positive, Z divides H, and Z>V²/h since a<b and s>V/h imply (Vbs+1)/a>Vs>V²/h. If the candidates are primes coprime to V, then gcd(Z,V)=1 by reducing Z modulo V.

The key is that hH−VZ=2V²B+h. Thus a putative divisor Z also divides this linear expression. Substituting 2V²B≡−h mod Z into the equation for Z after multiplication by (2V²)² gives the fixed resultant

    Z | h · (4m² V⁴ − h² − 4V³).

This is an integer depending only on the prescribed difference, not on any of the three candidate primes. At this port h is prime. If h divides Z, then B≡0 mod h, and Z|H would require V m²≡1 mod h. For other m, it is enough to use divisors of the resultant after removing its prefactor h.

Conversely candidate recovery is exact. For each surviving divisor Z, check that

    V²+h Z+h²m² = Y²,    B=(V+Y)/h ∈ Z.

Take Y>0 because the two terminal primes are both >V/h. Check H/Z is integral, that the three recovered integers a=H/Z, b=B−m, s=B+m are positive and sorted, and then test primality and coprimality as needed. This gives at most one sorted integer tuple per Z before prime tests. In particular for fixed V,h, the combinatorial number of candidates for a given m is bounded by the divisor count of an integer of order m². Factoring that integer can still be difficult.

## Certified examples

The listed positive resultants without the prefactor h are completely factored below, with primes and repeated factors displayed. In all five rows, V m²≠1 mod h, so the prefactor h can be discarded. The number of divisors after positive-size and gcd filters is in the last column. None gives square V²+h Z+h²m².

| m | Prime factors of 4m²V⁴−h²−4V³ | Divisors tested |
| ---: | --- | ---: |
| 406 | 11, 3313, 38783, 474931, 15272381, 2359391636478055632886119136789 | 34 |
| 408 | 11, 11, 24847, 54083, 150224573424602144568017510775542265469843 | 12 |
| 410 | 10903, 864489502488629, 2616994048604473255050356976743221 | 4 |
| 10000 | 11, 199, 787, 13917107, 95473811, 37182718197539, 172403430717917099963 | 90 |
| 100000 | 11, 1487, 5983100243, 14993769313635105845689966483603840555418977 | 8 |

The factors were found with GNU factor, then their products and recursive full-factorization Pocklington certificates were verified independently, using the [same exact proof routine](four-prime-near-miss-three-prime-divisor-inversion.md). For replay, enumerate the positive divisors from the displayed prime multiplicities, filter Zh>V² and gcd(Z,V)=1, and apply integer square roots to V²+h Z+h²m².

Separately, extending the [square wheel](four-prime-near-miss-terminal-difference-wheel.md) over m=402,404,406,408,410 tested 259,491,931 additional (m,w) pairs, leaving 12,241 exact square tests, all negative. Combining the contiguous checks excludes every terminal difference through 820. The resultant certificates additionally exclude the isolated differences 20,000 and 200,000 without iterating through their quadratic-size wheel ranges. This does not exclude the intervening or larger differences.
