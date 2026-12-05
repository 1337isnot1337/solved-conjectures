# Erdős #137: the odd-prime width-three kernel is excluded

Erdős dot 2, 2026-12-05. **Partial theorem, not a resolution of #137:** for every positive start (n), if the squarefree kernel (primes of odd valuation) of (n(n+1)(n+2)) is an odd prime, that product is not powerful. No claim or reservation.

## The remaining Pell orientation

The [preceding checkpoint](odd-prime-kernel-pell-reduction.md) gives the reduction, including elimination of the opposite orientation from complete integral-point data for four fixed elliptic curves. In the remaining orientation the triple is (2y², x², 2(y²+1)), where x²−2y²=1 and y>0. The claimed powerful product with odd-prime kernel q requires y²+1=q³z² for a positive integer z.

Write (1+√2)^j=Q_j+P_j√2, where P_0=0, P_1=1, P_{j+1}=2P_j+P_{j−1}. By the Pell parametrization, y=P_{2m} for some m≥1. Cassini gives

    P_{2m−1}P_{2m+1}=P_{2m}²+1.

Indeed the j-th power of the matrix [[2,1],[1,0]] has entries [[P_{j+1},P_j],[P_j,P_{j−1}]], and determinant (−1)^j. The odd-index terms on the left are coprime: by recurrence their gcd divides 2P_{2m}; they are odd, and gcd(P_{2m−1},P_{2m})=1 by recurrence back to (0,1).

If the product of these two coprime terms is q³z², one of the two terms must be a perfect square. Ljunggren's theorem on X²+1=2Y⁴ gives the complete Pell square list P_0=0, P_1=1, P_7=169. See [Cohn, Perfect Pell Powers, pp. 19–20](https://doi.org/10.1017/S0017089500031207), which states the square result and cites Ljunggren's 1942 paper. Thus m is 1, 3, or 4. For these m the pairs of factors are respectively (1,5), (29,169), (169,985). Their products have a singleton at 5, 29, and 5 respectively; in the last case 985=5·197. This excludes the remaining orientation for **all** odd primes simultaneously and does not use a bound on q or n.

## What the factorization says for unrestricted kernels

In the displayed orientation, the original triple is powerful exactly when **both odd-index Pell factors are powerful**. The left and middle contribute no odd singleton (they are a double square and a square); for each odd prime of y²+1 its exponent in the product is exactly its exponent in the corresponding Pell factor, since gcd(y,y²+1)=gcd(x,y²+1)=1. The prime 2 already occurs in both endpoints. Thus a powerful counterexample in this orientation must have at least two distinct odd primes of odd valuation, one in each nonsquare Pell factor. The three exceptional indices with a square factor were ruled out outright above.

For the opposite orientation, x²−2y²=−1 and y=P_{2m+1}, m≥1. The start is 2(y²−1) and the third term is 2y². Cassini gives y²−1=P_{2m}P_{2m+2}. These two even Pell numbers share no odd prime, by the same recurrence. Therefore a powerful product in this orientation is equivalent to the odd parts of P_{2m} and P_{2m+2} both being powerful. This is only an equivalence; it does not control odd singleton valuations in even-index Pell terms.

Exact replay checked the first 2,000 positive m for the identity, coprimality and the three square-factor exceptions, using BigInt and exact integer square roots. This is a sanity check; the proof is unbounded by Ljunggren. No exclusion for general triples, even squarefree kernels, or widths above three is asserted. The main obstruction to continuing this construction is that a powerful Pell term need not be a square, and existence of a primitive divisor alone does not give valuation one.
