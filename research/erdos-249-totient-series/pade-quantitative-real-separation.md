# Quantitative separation of unrestricted real carry phases

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [long-gap construction](pade-dense-rational-phases.md) rules out fine rational grids at the actual Padé tolerance. The same prime-gap rows give unconditional separation for **all real vectors**, but only at a much smaller tolerance. They also exclude some dense real families at the actual tolerance.

## Shorter search window and many disjoint tests

Fix 0<δ<C(1) from the [corrected long-gap theorem](https://www.ford126.web.illinois.edu/wwwpapers/gaps_sievedsets_Corrigendum.pdf#page=2), and put x=m/(log m)^δ. Pick δ' between δ and C(1) when applying the theorem, so x(log x)^δ'>m for large m. In the construction of the preceding note, the lifted odd sieve modulus has log Q=O(x). Use an auxiliary prime R∈[exp(x),2exp(x)], rather than exp(ηm). Linnik still gives at least exp(c x) distinct prime endpoints P, all at most X=exp(C x) for absolute positive constants (reducing c or enlarging C where needed). Discard primes below 2m and below the polynomial cutoff for prime powers. Thus g_P=φ(P)/2 is odd and g_(P+t) is even for 1≤t≤m, exactly as before. Selecting greedily with spacing >m preserves exp(c' x) endpoints. Their row blocks [P−m,P] are disjoint, lie in [m,X] and each contains m+1 consecutive indices.

## A block of odd determinant

For any selected P let G be the integer (m+1)×(m+1) matrix

    G_{j,t} = g_(P−j+t),      0≤j,t≤m.

Modulo two its diagonal is all ones and the positions t>j are zero. In particular det G is odd. Select real phase coefficients v=(1/2,θ₁,...,θ_m); the row phases Gv modulo one agree with the Fourier carry phases because B_i/4≡g_i/2 for i≥4. If Gv is within max-norm ε of an integer vector k, then the first coordinate of adj(G)(Gv−k) has absolute value at least 1/2: it is det(G)/2 minus an integer. On the other hand it has absolute value at most ε times the sum of the absolute entries in the first adjugate row. By Hadamard, that sum is at most (m+1) m^(m/2)(X+m)^m. Therefore every block contains a row with phase distance at least

    1/[2(m+1)m^(m/2)(X+m)^m] = exp(−O(m²/(log m)^δ)).

The positive lower bound holds with **no** condition on θ. Since there are exponentially many disjoint blocks, an O(m) budget of bad rows cannot hide these failures at a stricter tolerance. However the [Fourier fit forced by rationality](pade-carry-phase-dyadic.md) has tolerance only exp(−c m) with O(m) exceptions, so this does not contradict it. The difference of the two exponent scales is the remaining obstruction.

## Exclude dense families with few real parameters

Consider instead θ=β+Lη modulo one, where β is rational of common denominator D, L is an integer m×d matrix of column rank d with entries bounded by A≥1, and η∈ℝ^d is unrestricted. Allow every coordinate of θ to be nonzero. Let D₀=lcm(D,2) and W=mA(X+m).

In any one of the clean blocks, the matrix of coefficients for η has rank d: it is G times the (m+1)×d matrix obtained by prepending a zero row to L, and G is invertible. Its entries are bounded by W. Pick d independent rows to form a square M. If every row phase in the block is within ε of an integer, solve the equations at the chosen rows exactly for η*, using the known affine offset G(1/2,β). Then η* is rational with denominator dividing D₀|det M|. Each coordinate differs from η by at most d!W^(d−1)ε/|det M| by the adjugate formula. The discrepancy at every other row, including its initial ε error, is at most ε[1+d·d!W^d/|det M|]. Thus if

    ε D₀ (d+1) d! W^d < 1/2,                                   (1)

all the row phases for (1/2,β+Lη*) are exactly integer: they lie on the 1/[D₀|det M|] grid and are within half a grid step. But no such rational vector can have all phases integral, since odd det G would make its first coordinate 1/2 have odd denominator by Cramer's rule. For d=0 the same argument uses the grid directly with W^0=1.

For example, with the actual Fourier tolerance ε=2^(−m/8), if A,D are bounded by fixed powers of m, then (1) holds for d≤c_δ(log m)^δ with c_δ sufficiently small. It follows that every such dense low-parameter family fails on exponentially many distinct rows. Periodic coefficient vectors of fixed period, with arbitrary real values on the phases, are one example. Arbitrary real vectors are not confined to any of these families.

## A sharper target for the full conjecture

The unrestricted real bound is controlled by the ℓ¹ size of an *odd parity witness*: an integer combination of the rows whose g_i coefficient is odd and whose future totient coefficients cancel. The first row of adj(G) supplies one, but its size bound is above the Padé budget. Finding comparable parity witnesses of size exp(c m) with c smaller than the Fourier exponent, in more than O(m) disjoint row blocks somewhere in the admissible window, would close this particular gap. Neither the odd determinant nor diagonality modulo two provides that size bound by itself. No irrationality or priority claim.
