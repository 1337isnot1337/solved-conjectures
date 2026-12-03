# Long totient-parity gaps rule out dense rational Padé phases

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [previous carry-phase obstruction](pade-carry-phase-dyadic.md) ruled out sparse real coefficients. A long-gap sieve rules out rational grids of controlled mesh at **any support size**, by a separate argument.

## Results

Put g_i=φ(i)/2 for i≥3. Let X=⌊2^(m/4)⌋ and ε=2^(−m/8). There is an absolute c>0 such that for sufficiently large m:

1. There are at least exp(cm) primes P∈[2m,X], congruent to 3 mod 4, with g_P odd and g_(P+j) even for all 1≤j≤m.
2. Every nonzero binary recurrence ∑_{j=0}^m u_j g_(i+j)=0 modulo two fails on at least exp(cm) indices i∈[m,X].
3. No rational vector β can give ||∑_{j=1}^m β_j g_(i+j)+B_i/4||≤ε at all but O(m) of these indices if its common denominator D satisfies lcm(D,2)≤1/(4ε). This also excludes real vectors at ℓ¹-distance at most 1/[4 lcm(D,2)(X+m)] from any such grid vector.

The carry-phase necessity from rationality applies at these parameters: take the Fourier cube height H=⌊2^(m/4)⌋. The Padé residual bound (X+1)H(X+m+2)2^(−m) tends to zero and the Fourier bound again allows only O(m) exceptions at tolerance ε. This note excludes a class of fits, not their arbitrary real coefficients.

## An isolated prime at the edge of a long parity gap

Apply [Ford–Konyagin–Maynard–Pomerance–Tao, *Long gaps in sieved sets*, corrected Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/gaps_sievedsets_Corrigendum.pdf#page=2) to the sieve that removes 0 mod q for every odd prime q and removes nothing at 2. It is one-dimensional by Mertens, nondegenerate, 1-bounded and 1-supported; omitting one prime only changes the Mertens constant. Fix 0<δ<C(1). With x=m/(log m)^(δ/2), the theorem produces an interval of length >m every member of which is divisible by an odd prime ≤x. Extend its left edge to the first preceding unsieved integer a. Such an integer exists by periodicity and nonempty sifted set. Then a is coprime to the odd primorial up to x, and each a+j, 1≤j≤m, has an odd prime divisor q≤x.

Preserve the residue of P≡a mod q at every odd q≤x, but lift it modulo q^(h_q), where h_q=1+⌈log_q(m+1)⌉. Among the q^(h_q−1) lifts, at most m are forbidden by P+j≡0 mod q^(h_q), 1≤j≤m, so a permitted lift exists. These lifts preserve the odd divisors supplied by the sieve while bounding their valuations. The lifted odd modulus Q satisfies

    log Q ≤ π(x)log(m+1) + 2∑_{q≤x}log q = O(x) = o(m),

using log x≈log m. Moreover every q^(h_q)≤q²(m+1) is polynomial in m. For any sufficiently large P in this class, each P+j has an odd divisor q≤x but is neither a power of q nor twice a power of q: its q-valuation is less than h_q while its size is greater than 2q^(h_q). Consequently g_(P+j) is even. In fact the only positive n≥3 for which φ(n) has 2-adic valuation one are 4, odd prime powers q^t with q≡3 mod 4, and twice those prime powers, by multiplicativity and the totient of a power of two. This is why removing the prime 2 from the covering sieve and lifting the odd moduli are both important.

Take P≡3 mod 4 in addition. Pick an auxiliary prime R∈[exp(ηm),2exp(ηm)] distinct from the divisors of 4Q, where η>0 is a sufficiently small absolute constant. Let P range over all nonzero residue classes mod R. Every combined class modulo 4QR is reduced. [Linnik's least-prime theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1) supplies distinct primes P≤exp(Lηm+o(m))≤X for η small in terms of its absolute exponent L. There are R−1 distinct choices. Discarding the polynomially many primes at most max(2m,2 max_q q^(h_q)) leaves ≥exp(cm) prime endpoints, each with odd g_P. This proves the first assertion without requiring prime distribution in one fixed large modulus.

## Robust recurrence failure and exact rational grids

For a nonzero recurrence choose its first nonzero shift j₀. At i=P−j₀ the term at j₀ is odd, all earlier coefficients are zero, and every later term is even by the parity gap. The distinct endpoints give distinct failing rows in [m,X], proving the second assertion.

For every i≥4, B_i=2B_(i−1)+φ(i) implies B_i/4≡g_i/2 mod one, because B_(i−1) is even. Let D₀=lcm(D,2). If a fit is within ε of an integer on the 1/D₀ grid, it is exactly integral there. If it arises as a perturbation of a grid fit, the perturbation at any row is ≤(X+m)||θ−β||₁≤1/(4D₀); the sum of this and ε is ≤1/(2D₀), again forcing exact integrality for the grid vector at every good row. On multiplying by D₀ the grid condition is

    (D₀/2)g_i + ∑_{j=1}^m (D₀β_j)g_(i+j) ≡ 0 (mod D₀).

Write v=v₂(D₀)≥1. Divide by the highest power of two common to all coefficients on the left, which is at most 2^(v−1) because of the first coefficient. Reducing modulo two gives a **nonzero** binary recurrence, contradicting the second assertion. Note this descent does not require the grid denominator to be a power of two.

## Remaining gap

The Fourier method supplies a real vector θ with no rational-grid information. The prime-gap construction exposes the mod-two recurrence that *would* exist under an appropriately fine rational restriction; it does not pin a dense real vector to that grid. In particular, selecting m prime rows can give an invertible matrix modulo two without a useful small integer inverse or small determinant at the available tolerance. No denominator of S is excluded unconditionally here, and no irrationality conclusion is claimed.
