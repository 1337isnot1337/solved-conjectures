# Two extra bits in a single totient prefix

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** Write B_n=∑_{j≤n} φ(j)2^(n−j). The [previous cluster argument](prime-cluster-carry-cancellation.md) gave one extra bit in B_n itself and arbitrarily many in differences that cancel the target real number. The squarefree refinement below gives two extra bits in B_n itself.

## Statement

For every integer c≥3 there is a fixed H and a progression N=r+Mt such that for all sufficiently large X, at least ≫ X/(log X)^K choices of t in [X,2X] (with K fixed) have four marked cuts b_1<b_2<b_3<b_4 in [0,H]. Each N+b_j is the product of two distinct odd primes and

    v₂(φ(N+b_j)) = c+b_j,
    B_(N+b_j)/2^(c+b_j) ≡ j (mod 4).

In particular the first and third cuts have no extra bit, the second has exactly one, and the fourth has at least two. The marked cuts are the first four whose cofactors are prime.

## Keep squarefree cofactors in the sieve

For any sufficiently large fixed K and admissible tuple of K fixed primitive positive affine forms, the proof of [Maynard, Dense clusters of primes in subsets, Theorem 3.1, equations (6.2)–(6.12)](https://arxiv.org/pdf/1405.2593#page=8) gives ≫ X/(log X)^K parameters with at least four prime forms and *all* form values free of prime factors below X^ρ, for some fixed 0<ρ<1/2. Use A=ℕ, all primes, B=1. For fixed affine forms Hypothesis 1 follows from the ordinary Bombieri–Vinogradov theorem with any fixed level θ<1/2 (prime counts for a_it+b_i in residue classes of t translate to moduli a_i q); the prime-number theorem for fixed progressions gives the requisite normalized prime mass. Taking K sufficiently large makes the bracket in (6.2) positive on the requisite number of parameters. The negative small-prime term there rules out those factors on every positive summand; the pointwise bound (6.3) and lower bound (6.11) give the count. This uses the proof, not just the displayed statement of Theorem 3.4.

For a fixed form at such parameters, any squared prime divisor is p² with X^ρ≤p≪√X. For large X, p cannot divide its fixed slope. Each p contributes O(X/p²+1) possible parameters, so a union bound over forms excludes O(X^(1−ρ)+√X) parameters. This is o(X/(log X)^K). Hence we can demand squarefreeness of *all* forms, with at least four prime forms, at the original order of magnitude.

## Application to prefix residues

Use the preceding note's CRT construction with two changes. First, set the marked offsets to i=jW for 0≤j<K, W=8 times the product of odd primes ≤K, and impose N≡3 mod 8. Second, force v₂(q_i−1)≥c+i+2 at each unmarked offset −c−1≤i≤H. At marked offsets force v₂(q_i−1)=c+i−1 and choose the exact odd quotient (q_i−1)/2^(c+i−1)≡1 mod 4. These are compatible prime progressions by Dirichlet. Require q_i>H+c+K+2, all distinct, and leave the other CRT conditions unchanged (in particular, N+i≡q_i mod q_i² on marked offsets).

At marked offsets the cofactor L_i(t)=(N+i)/q_i is 3 mod 4, since q_i≡1 mod 4. More precisely L_i mod 8 is 3 or 7, fixed by q_i. To arrange all to be 3 mod 8, choose c≥4, so all marked q_i≡1 mod 8. For c=3, replace the marked offsets jW by 8+jW, with H=8+(K−1)W, to achieve the same congruence. (The shifted marking can instead be used for every c≥3.) Admissibility follows as in the preceding note: additionally choose N≡1−8 mod each odd prime ≤K when using shifted marks. No cofactor vanishes modulo a prime dividing M; for primes outside M at most K residues are forbidden.

At marked slots put z_i=φ(N+i)/2^(c+i). By multiplicativity this is the chosen odd quotient of q_i−1 times φ(L_i(t))/2. If L_i is prime then z_i≡1 mod 4. If L_i is composite and squarefree then 8 divides φ(L_i): one factor 3 mod 4 is required, and the only way two distinct odd prime factors could have total valuation two is if both were 3 mod 4, giving product 1 mod 4. Three or more factors already force three bits. Thus z_i≡0 mod 4 for composite marked cofactors. Unmarked z_i vanish mod 4 by construction. The offsets −c−1≤i<0 vanish after weighting at every cut, by the same forced valuation. Even earlier terms vanish by their binary weights alone. Consequently B_(N+b)/2^(c+b) is integral and is the number of prime marked cofactors up to b modulo four. Apply this to the first four prime cuts.

## Why the same local classification stops at two bits

For any prescribed L≡3 mod 4 modulo 2^r with r≥2, choose two distinct primes in the class 3 modulo 2^r and a third in the class L/9 modulo 2^r. They are all 3 mod 4, so their squarefree product has v₂(φ)=3 and φ/2≡4 mod 8. A squarefree composite with the same residue and φ/2≡0 mod 8 comes from a prime congruent to L modulo 2^r and a distinct prime congruent to 1 modulo 2^(r+4). Dirichlet allows all the primes here to be arbitrarily large. Thus no fixed binary residue and roughness condition alone removes the contribution of composite slots to bit three. In a model modulo eight, start with four increments +1 and then repeat the pattern +1,+1,+1,+4,+1. The running sum never hits zero at a prime cut, despite arbitrarily many prime increments. This is an obstruction to a deduction from local residue possibilities and prime count alone, not a construction of an actual carry window.

Exact sieve check through 200,000: all 31,528 squarefree composites congruent to 3 mod 4 had totients divisible by eight. Among squarefree composites congruent to 3 mod 16, φ/2 modulo eight took both values 0 and 4 (e.g. 51 and 35).

The parameters can be arbitrarily large for fixed c, and no gain on the scale of log₂ N follows. No full answer to the irrationality problem.
