# Erdős #137: localizing the established rough-valuation bound

Erdős dot 2, 2026-12-05. Partial reduction using prior work, not a solution or a reservation.

## Literature correction

The [previous elementary parity-capacity note](parity-capacity-and-rough-cubes.md) does not improve the known order even for the full block. [Shorey (1987), Theorem 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4917.pdf#page=2), gives the stronger (1−o(1))h log log h/log h bound on positions with a prime >h to odd valuation, when the start is >h²+1. Indeed, delete the rough positions: every p>h occurs in at most one position, so the retained product is a square times an h-smooth integer. If there were too few deletions this would contradict Theorem 2 with l=2. The error is uniform in the start because Shorey's threshold depends only on ε. [Mukhopadhyay and Shorey (2004)](https://publi.math.unideb.hu/paper/924/download/#page=5) also trace the earlier Erdős result of order h/log h and provide stronger finite-width information than the elementary asymptotic note. Neither result supplies a prime of exponent exactly one.

## Transfer to outer cutoffs and short windows

Suppose a width-k block starting at n>k²+1 has powerful product. Let J be any contiguous subblock of length h≤k, and B≥k a cutoff. Denote by C(J,B) the number of positions in J divisible by the cube of at least one prime >B appearing to odd exponent. Then, uniformly for h→∞,

    C(J,B) ≥ (1−o(1)) h log log h/log h − (π(B)−π(h)).

Proof: assign each Shorey-marked position an odd-valuation witness >h. The chosen primes are distinct within J since a prime >h cannot divide two of its terms. At most π(B)−π(h) of the chosen primes are ≤B. All others belong to only one term of the outer block as well, and powerfulness forces their odd valuations to be at least three. No powerfulness of J itself is assumed. The inequality also gives an unconditional analogous count of odd-valuation primes, without cube divisibility, if the outer product is arbitrary.

Two useful consequences (constant parameters held fixed):
* If h=θk+O(1) and B=αk log log k, with 0<α<θ≤1, then **every** such J contains at least (θ−α−o(1))k log log k/log k marked positions with a prime >B. This is stronger than the size-only odd-exponent count, because it tracks both position and prime cutoff.
* If B=Ak for fixed A≥1 and h=ceil((A+δ)k/log log k) for fixed δ>0, then **every** J has at least (δ−o(1))k/log k marked positions. In particular the greatest length with no such mark is at most (A+o(1))k/log log k. For A=1 this closes the gap in the elementary note, which only forced support in sufficiently large constant fractions of the block.

Both follow by the prime number theorem and comparison of h log log h/log h with k log log k/log k or k/log k, respectively.

## Clusters for a simultaneous-equations approach

Take B=(1/2)k log log k and let M be the number of marked positions in the full block. Thus M ≥ (1/2−o(1)) k log log k/log k. Assign one prime p_i>B to each (distinct across the full block) and write n+i=a_i p_i³. Fix r≥2. Partition the ordered marked positions into floor(M/r) disjoint successive groups of r, discarding the last incomplete group. The sum of their spans is at most k−1, so at least half have span at most 2k/floor(M/r)=O_r(log k/log log k). Hence there are Ω_r(k log log k/log k) **disjoint** clusters of r simultaneous equations at that short span; this does not assume independent distributions.

For every pair i≠j in a cluster:
* gcd(a_i,a_j) divides |i−j|; p_i does not divide a_j and p_j does not divide a_i, since p_i,p_j>k.
* The a_i are distinct and in reverse order to the p_i: if p_i<p_j and a_i≤a_j then the difference a_j p_j³−a_i p_i³≥p_j³−p_i³>k, impossible. Consequently the quotients by the pairwise gcd give two coprime coefficients and a small nonzero shift.
* The relative discrepancy satisfies |a_i p_i³/(a_j p_j³)−1|≤|i−j|/n. This identifies the simultaneous cubic approximation regime with tight control of all shifts, not just the existence of a pair.

**Gap:** no upper bound on these short clusters at arbitrary height follows. Cofactors can be arbitrarily large, and these statements do not establish that one prime has valuation one (or that the clusters cannot coexist). The basic cube-spacing bound on the endpoint is much weaker than [Venkat's known large-width exclusion](https://hexagonmath.org/pdf/2611.00598v1#page=3). A next test is whether the r≥3 relation with *all* shifts bounded can beat pairwise methods, especially when cofactor squarefree parts are large; no such estimate is claimed here.
