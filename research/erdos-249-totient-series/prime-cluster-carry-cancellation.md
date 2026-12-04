# Unconditional cancellation in totient carry windows

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or resolution.** Let B_n=∑_(j≤n)φ(j)2^(n−j). The [isolated prime construction](exceptional-prime-carries.md) made a large valuation term without cancellation. The next construction proves that cancellation between terms tied at the lowest valuation genuinely occurs, unconditionally.

## Result

Fix any integer c≥3 and gain J≥1. There exists a finite length H depending on these parameters and infinitely many origins N with the following two properties.

1. At some n in [N,N+H], which is the product of two distinct odd primes, v_2(B_n) is strictly larger than v_2(φ(n)). In particular the last coefficient cannot itself explain the carry.
2. For some a<b in [0,H] there is a positive finite-window difference B_(N+b)−2^(b−a) B_(N+a) whose valuation is at least J above the minimum valuation of its individual weighted totient terms. The last term itself achieves the minimum, and N+b is again a product of two distinct odd primes.

The theorem does not claim an absolute carry gain J in property 1. In property 2 the difference removes the constant S exactly, so that high valuation by itself is not an irrationality certificate.

## Build admissible prime cofactors on aligned slots

Use [Maynard, Dense clusters of primes in subsets, Theorem 3.4](https://arxiv.org/pdf/1405.2593#page=3) with the requested prime count 2^J+1 and with x=y; choose the resulting fixed number K of forms. In this application its conclusion is ≫ X/(log X)^K parameters in [X,2X] with at least 2^J+1 prime forms, once X is sufficiently large for the fixed forms.

Let W=4 times the product of odd primes up to K. Mark the equally spaced offsets h_j=jW for j=0,…,K−1, and put H=(K−1)W. Choose a distinct prime q_i>H+c+K for each offset −c≤i≤H. At marked offsets require v_2(q_i−1)=c+i−1, by choosing the corresponding exact residue mod 2^(c+i); at unmarked offsets require v_2(q_i−1)≥c+i+1. All these prime choices follow from Dirichlet. At each marked offset q_i≡1 mod 4.

Fix an arithmetic progression N=r+Mt by the Chinese remainder theorem:

* N≡3 mod 4 and N≡1 mod each odd prime ≤K;
* N+i≡q_i mod q_i² for all marked i;
* N+i≡0 mod q_i for all unmarked i.

For a marked i the cofactor L_i(t)=(r+i+Mt)/q_i is an integral affine form, identically 3 mod 4 and 1 mod q_i. It is coprime to its slope M/q_i at every t: small primes dividing M have nonzero residues by the first condition, q_i has residue 1, and q_l for l≠i sees nonzero i−l in the numerator since q_l>H+c. Thus none of the forms vanishes mod a prime dividing M; at a prime not dividing M there are at most K roots, fewer than that prime. The system is admissible. Forms are distinct and nonproportional since distinct i give distinct ratios (r+i)/M of intercept to slope. Choose a positive representative r large enough to ensure positive intercepts, which does not affect any condition.

By Maynard there are infinitely many t for which at least 2^J+1 marked cofactors are prime and no marked cofactor is a proper prime power. Indeed for fixed forms among t≤2X the latter excluded set has size O(X^(1/2) log X), negligible next to X/(log X)^K. All quantities other than X are fixed for this comparison.

## Carry parity and the deeper finite-window cancellation

For t as above and N sufficiently large, define z_i=φ(N+i)/2^(c+i) at 0≤i≤H. At unmarked i, z_i is an even integer by the forced prime divisor. At marked i, multiplicativity gives φ(N+i)=(q_i−1)φ(L_i(t)), because the cofactor is 1 mod q_i. As L_i is odd and 3 mod 4, v_2(φ(L_i))≥1 and it is exactly 1 if and only if L_i is a power of a prime 3 mod 4. Proper powers were discarded, so z_i is odd exactly at the marked prime cofactors.

At every cut b in [0,H], B_(N+b) is divisible by 2^(c+b), and its normalized value modulo two is ∑_(0≤i≤b) z_i mod 2. To see this, every offset −c≤i<0 is unmarked and its weighted term has valuation at least c+b+1 by the forced prime. Earlier offsets are automatically killed by the binary weight. At the second prime cofactor cut the sum has even parity, whereas the last term has valuation exactly c+b. The endpoint is q_b times a distinct prime, proving property 1. The same holds at every even-numbered prime cut.

For property 2, take the values B_(N+b)/2^(c+b) modulo 2^J at the ≥2^J+1 prime cofactor cuts. Two, a<b, agree by pigeonhole. Subtract the corresponding integer values. Multiplying back gives the asserted divisibility of B_(N+b)−2^(b−a) B_(N+a). All terms of this finite window have valuation at least c+b, and the last has exactly c+b. The window sum is positive since every totient in it is positive.

## Why the analogous prime-index case is less accessible

For a prime P with v_2(P−1)=3 there is an exact diagnosis already at depth four. The odd part of P−1 exceeds one (otherwise P=9), so v_2(φ(P−1))≥3. Terms of lag three or more vanish modulo 16 by parity and the weights. Hence

    B_P ≡ (P−1)+4φ(P−2) (mod 16),

and 16 divides B_P exactly when P−2 is an odd power of a prime 3 mod 4. The exponent-one subcase requires twin primes with P≡9 mod 16. The possible prime-power exceptions have size O(X^(1/3) log X) up to X, since their exponents are odd. The affine-cofactor construction avoids insisting on a particular prime pair; this is why it can use Maynard unconditionally.

No valuation/index comparison on the scale log_2 N follows. For fixed c,J the construction allows N arbitrarily large, and in property 2 the S-dependent parts cancel identically. The [prior literature](https://erdosproblems.ai/wiki/research/leads/totient_binary_series) treats prime-cofactor windows and whole-class obstructions, but the bounds here are for selected representatives with several prime cofactors. No priority claim or reservation.
