# Kelly–Ulam: an unconditional polynomial barrier in the distinct-decoration model

**2026-12-16. Restricted research checkpoint.** Removes the group-section hypothesis from a weaker bound on overlap. The bound concerns fixed-core parity selectors with distinct rooted decoration types and no common core cards, not all graph pairs. Direct written audit; no independent review, formal verification, or priority claim.

## Statement

In the [distinct rooted-decoration setup](ROOTED-PRUNING-CAPACITY.md), let K have b vertices, t of them the intrinsic ports, and let ℓ be the size of the largest weak component of matched-pruning transitions on the t types. Let n be the parent order and D its unmatched-card count. For ℓ>20,

    b−t ≥ ℓ(ℓ−1),             D ≥ n/ℓ + (ℓ−1)^2.

Consequently every such pair, whether its lift splits or not, satisfies

    D ≥ (3/2^(2/3)) n^(2/3) − O(n^(1/3)).

The stronger split-case bound of order n/log n remains unchanged. For an odd-order kernel coprime to ℓ, a corresponding cubic bound on b−t gives an unmatched-card lower bound of order n^(3/4).

## The core action on auxiliary vertices

The active-transposition argument from the preceding note shows that the port image contains the full alternating group A_C on the largest component C, acting trivially on all other ports, and contains no odd permutation supported only on C. Let E be the inverse image of that A_C subgroup in Aut(K), with surjection π:E→A_C and kernel M. Write X for the b−t vertices that are not ports. The group E acts on X since the ports are an invariant set. There are two cases.

**Nonsplit case.** Let N be the kernel of the E action on X. Then π(N) is normal in A_C, so for ℓ>20 it is trivial or all of A_C by simplicity. If it is trivial, N fixes all ports and all auxiliary vertices; hence N=1. If it is all of A_C, the restriction of π to N is an isomorphism: any element of its kernel would fix both X and the full port set pointwise. Its inverse would give a section of π, contradicting nonsplitting. Thus the action on *auxiliary vertices alone* is faithful. Applying [Guralnick–Liebeck, Theorem 1.1](https://arxiv.org/pdf/1710.10838) to E gives |X|≥ℓ(ℓ−1). When ℓ>22 and gcd(2ℓ,|M|)=1, their Theorem 2.2 strengthens this to |X|≥ℓ(ℓ−1)(ℓ−2)/2.

**Split case.** Restrict the action to a section A_C≤E. If |X| were less than half the central binomial coefficient, every A_C orbit in X would have index below that threshold. The port orbits also have index below it, since they have sizes ℓ and 1. Therefore the [Dixon–Mortimer pair-orbit extension argument](SPLIT-SELECTOR-OVERLAP-BARRIER.md#2-a-small-split-action-cannot-distinguish-parity) applies to *all* orbits on the core: each orbit extends to S_C, all pair orbits remain unchanged, the port action on C is natural, and all other ports stay fixed. This realizes a forbidden odd port permutation. Thus |X|≥(1/2)binom(ℓ,floor(ℓ/2)). For ℓ>20 this exceeds ℓ(ℓ−1), as already seen by comparing the central coefficient with the coefficient for subsets of size three. It also dominates the cubic bound asymptotically.

## Counting deficiency

Write W for the outside order and U for the unmatched outside deletions. From the componentwise capacity bound, W≤ℓ U+t(ℓ−1)/2. Since all b core deletions are unmatched and n=b+W,

    D=b+U ≥ n/ℓ + (1−1/ℓ)(b−t/2)
          ≥ n/ℓ + (1−1/ℓ)|X|.

Insert the quadratic bound to obtain D≥n/ℓ+(ℓ−1)^2 for ℓ>20. For bounded ℓ, the term n/ℓ alone yields a linear bound and suffices for the claimed asymptotic lower bound. If ℓ≥2n^(1/3), the square term alone exceeds the claimed leading constant for large n. Otherwise (ℓ−1)^2≥ℓ²−O(n^(1/3)), and the minimum of n/x+x² over positive reals occurs at x=(n/2)^(1/3), with value (3/2^(2/3))n^(2/3). This gives the uniform estimate. Under the cubic-size condition, the same optimization of n/x+(1/2−o(1))x³ yields a leading lower bound (4/3)(3/2)^(1/4)n^(3/4)−o(n^(3/4)); bounded ℓ again gives a linear estimate.

## Attribution and limits

[Babai](https://people.cs.uchicago.edu/~laci/papers/17nonsplit.pdf) obtained the first asymptotic quadratic lower bound for nonsplit alternating extensions. The stronger quadratic coefficient and coprime-kernel improvement here are from [Guralnick and Liebeck](https://arxiv.org/abs/1710.10838), not new permutation-group theorems. Their small-degree nonsplit permutation representations do not by themselves give graph selectors forbidding odd port lifts. The split argument uses [Dixon–Mortimer](https://doi.org/10.1007/978-1-4612-0731-3); the underlying shared-card parity mechanism is attributed to [Ivanov](https://arxiv.org/abs/2608.11930v1). This note converts the known group-size bounds into a bound for the explicit graph-overlap framework, using the faithful-action reduction to remove the ports from the degree count.

Audit: the relevant extension is the preimage of A_C fixing the *other* ports, not any ambient extension. N acts faithfully through π precisely when it has trivial intersection with M, which follows because N already fixes X pointwise. The weighted capacity and absence of shared core cards are essential to the numerical conclusion. An exponential lower bound for nonsplit **graph selectors** does not follow from these group theorems and is not asserted.
