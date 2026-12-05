# Excluding the two-quartic terminal split at even seeds

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This closes the (1,2,4,4) rational-polynomial extension shape at even seeds with distinct odd prime candidates coprime to the seed. It does not resolve other degree patterns, isolated widths outside a polynomial identity, odd seeds, or the infinitude conjecture.

The [preceding gap sieve](four-prime-single-quadratic-quartic-sieve.md) reduced the only remaining quartic split to

    (X²+AX+B)(X²−AX+B),   X=2t+d,   K=Q(sqrt(−h)),
    d=a²,   y=Re(B)=±8au,    h=u² H,
    H=(a⁶−64u²)/(4a²u²−1) ∈ Z_{>0},

where u is positive odd, a is positive odd, and every prime divisor of a is 1 mod 4. Here B=y+z sqrt(−h) with yz=8d, so in the basis 1,sqrt(−H) we have B=±(8au+a sqrt(−H)), consistently choosing the sign. This note uses the additional requirement that A itself lie in K, rather than just testing the rational norm of B.

Set C=±8au+a⁴−2u²H, using the sign of y. Comparing the X² coefficient gives A²=2(C±a sqrt(−H)). Write A=w+v sqrt(−H) with w,v rational. The imaginary coefficient implies wv=±a, so w≠0. Change the sign of A to make w>0. The real coefficient then gives w²−a²H/w²=2C. In particular w² is a rational root of the monic integer polynomial Z²−2CZ−a²H, so w² is integral and hence so is w.

Write Q=a³±8u, again using the same sign. The equation defining H gives 4a²u²H=a⁶−64u²+H. Multiplying the real-coefficient equation by a² and substituting yields the exact identity

    a² w² − Q² = H(a⁴−w²)/w².                        (1)

Moreover H≥1 implies (4a²+64)u²≤a⁶+1, hence u<a²/2. For a≥8, this gives Q/a>a²−4a≥a²/2. The map w ↦ a²w²+H−Ha⁴/w² is strictly increasing for w>0, and takes value a⁶ at w=a². At w=Q/a its difference from Q² has the sign of Q−a³. Since its value at the actual w is Q², w lies strictly between a² and Q/a; strictness uses u>0. In particular

    a²/2 < w < 3a²/2,    |w−a²| < 8u/a.

The right side of (1) accordingly has absolute value less than 80uH/a³. Also H≤a⁴/(3u²), because 4a²u²−1≥3a²u². The right side is therefore less than or equal to (80/3)a/u, which is strictly less than a³ for a≥8. But the left side is the product (aw−Q)(aw+Q). Its first factor is a nonzero integer by strict betweenness, and its second exceeds a³ since both aw and Q exceed a³/2. This contradicts (1).

The only possible a<8 are 1 and 5. At a=1, a⁶−64u²<0 for every positive integer u. At a=5, u is one of 1,3,5,7,9,11 from u<a²/2. The remainders of a⁶−64u² on division by 4a²u²−1 are respectively 18, 665, 1530, 2691, 2342, 7881. None vanishes. These six divisions complete the exclusion uniformly in the first gap. The prior quadratic-in-X² split remains excluded by the coprime difference-of-squares argument in the preceding note.
