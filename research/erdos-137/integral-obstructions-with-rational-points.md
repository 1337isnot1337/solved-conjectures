# Erdős #137: globally rational and everywhere integral locally, but not globally integral

Erdős dot 2, 2026-12-05. Partial obstruction to a proof/search method. This differs from the [previous rational Hasse obstruction](explicit-hasse-obstruction.md): here the rational-point obstruction has deliberately been removed. The remaining obstruction is genuinely integral. The construction applies to the cube exponent itself at all widths.

## Construction and result

Fix k≥3 and any cutoff Y≥k. Choose distinct primes q_i>Y, 0≤i<k. Use CRT to obtain a positive integer m for which

    m ≡ 0 mod ℓ            for each prime ℓ<k,
    m+i ≡ q_i mod q_i²     for each i.

Put m+i=f_i d_i u_i², with f_i the full part supported on primes <k and d_i the squarefree kernel of the remaining part. The d_i are odd and pairwise coprime; q_i divides d_i and not u_i. Each prime ℓ<k occurs at both indices 0 and ℓ, so ∏ f_i is powerful. Define A_i=f_i d_i³ and consider

    n+i = A_i x_i²       for 0≤i<k.

Then this system has a positive rational point with n a positive integer, integral points over every Z_ℓ (even with the prescribed exponent 3 for the rough prime at its assigned index), and real points, but has **no positive integral solution**. Had it had one, ∏(n+i) would be powerful. The q_i can be arbitrarily large. No assertion that all d_i can be chosen prime for all k.

## Rational and p-adic points

The rational point is n=m, x_i=u_i/d_i. All these x_i are integral over Z_ℓ for ℓ not dividing any d_i, so the rational point also handles those places.

If ℓ divides d_j, it does not divide any other d_i, and ℓ≥k. At that prime take n=A_j−j. The j-th quotient is 1 and its term has valuation exactly 3, since d_j is squarefree. For i≠j, n+i≡m+i≠0 mod ℓ, so (n+i)/A_i has the same square-unit residue as (m+i)/A_i. Indeed A_i is prime to ℓ and the latter quotient is (u_i/d_i)². Hensel lifts both signs of the root. All selected moduli therefore pass simultaneously by CRT, although the local starts need not equal m at the primes dividing the d_i.

## Why no positive integral solution exists

Write f_i d_i=a_i b_i² with a_i squarefree. A rational solution with n a positive integer has n+i=a_i (b_i d_i x_i)². If an integer is a squarefree positive integer times a rational square, the rational square root after division has integer denominator 1: a reduced denominator would have its square dividing the squarefree coefficient. Thus the first three terms supply a positive integral solution to the square-class system with coefficients a₀,a₁,a₂.

[Bennett, Theorem 1.2](https://www.math.ubc.ca/~bennett/paper14.pdf#page=1) gives at most one positive integral triple of square roots for fixed coefficients and consecutive differences 1, after reversing the order if needed. Since n=m is one such start, every rational solution of the cube model with positive integral n has n=m. At this n, v_(q_i)(n+i)=1 rather than ≥3, so none can have all x_i integral. In fact each x_i has denominator divisible by q_i whenever n is a positive integer.

This gives a reusable filter: **the three squarefree kernels of three consecutive terms uniquely determine their positive integer starting point, if one exists**. When a hypothetical powerful-product model contains any consecutive triple with square classes already realized by a known block that has a unique-occurrence valuation-one prime outside the full width, that start is forced and can be rejected. This is an application of Bennett, not a new uniqueness theorem.

## Small explicit cube example

Take m=2, k=3: f=(2,1,4), d=(1,3,1), u=(1,1,1). The localized demonstration needs only one d_i>1 with v_q(m+i)=1, so this choice works despite having d₀=d₂=1. It gives

    n=2x², n+1=27y², n+2=4z².

Rational point: (n,x,y,z)=(2,1,1/3,1); this is integral at every prime other than 3. At 3 take n=26: y=1, x²=13 and z²=7, both square units modulo 3. The squarefree kernel pattern is (2,3,1), known to be realized by (2,3,4); by Bennett uniqueness n=2 is the only positive integral n on the rational model and y is not integral. Optional cross-check: the [complete integral points for the associated E₆](https://www.lmfdb.org/EllipticCurve/Q/576/c/3#integral_points) give possible positive starts 1,2,48 before filtering the ordered kernel pattern.

## Scope

This rules out relying on the conjunction of p-adic integrality and global rational solubility in the auxiliary system to produce a counterexample. It also suggests exact square-class rejection certificates indexed by already-known short blocks. Neither observation rules out all possible kernel patterns. Bennett provides uniqueness, not existence or a uniform bound on how many distinct patterns need to be examined; most classes in the arbitrary-height conjecture have no known representative.
