# The odd-seed two-quartic obstruction

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). Together with the [even-seed proof](four-prime-single-quadratic-quartic-closure.md), this closes the (1,2,4,4) rational-polynomial extension shape at every primary pseudoperfect seed. It also shows the earlier (1,2,4,6) obstruction applies to odd seeds. The (1,2,4,8) shape and the other quadratic count branches are not excluded here.

Assume t≥2 is an odd integer seed and four new prime candidates form an exact extension. Each prime is >t because the reciprocal sum of the new primes plus the positive final remainder equals 1/t. Write the first candidate t+d and the unique quadratic (D+h)/d, D=t(t+d). Both are odd, so d is even and h is odd. Coprimality of the new primes with t and with each other gives gcd(d,t)=gcd(D,h)=1 and h≡−t² (mod d).

The same degree-eight norm from the [gap sieve](four-prime-single-quadratic-quartic-sieve.md) applies. Put d=2f, x=t+f and K=Q(sqrt(−h)). The monic even quartic over K requiring a split is now

    x⁴+(h−2f²)x²+f²(f²−h)+2f sqrt(−h).

The no-linear-terms splitting again implies h⁴+16hd² is a square. The preceding difference-of-squares exclusion only needs h odd and gcd(d,h)=1; d need not be odd. Indeed after h=l² and L²=l⁶+16d², the two coprime positive halves (L±l³)/2 still have product (2d)². They are therefore squares v²,w² with vw=2d, and the previous coprime cube factors give an odd prime 3 mod 4 dividing d. This contradicts h≡−t² modulo that prime. In particular this also rules out a rational quadratic factor in the norm: at its root D lies in K and solves D²+hD=±d sqrt(−h), which requires the same square norm. This removes (1,2,4,6) at odd seeds.

The alternative split is (x²+Ax+B)(x²−Ax+B). Set B=y+z sqrt(−h). The constant term gives yz=f and

    y²(f⁴−y²) = f² h(y²−1).

Here y≠0 is an integer: y² is rational and satisfies a monic integer quadratic. For a prime p|f with e=v_p(f)>0 we have p|y, then the right side has valuation 2e since h is coprime to f. If v_p(y)≥2e the left side has valuation at least 8e; otherwise it has valuation 4v_p(y). Thus v_p(y)=e/2 even at p=2. Write f=a² and y=±aY with Y>0 and gcd(Y,a)=1. This gives

    Y²(a⁶−Y²) = h(a²Y²−1).                            (1)

For every p|a, equation (1) gives h≡Y⁴ (mod p), excluding p≡3 mod 4 by h≡−t² modulo p. If 2|a, then Y is odd and (1) gives h≡1 (mod 4), also contradicting h≡−t² (mod 4). Hence a is odd.

If a=1, equation (1) with h>0 implies Y=1, so B=±(1+sqrt(−h)). Write A=w+v sqrt(−h); matching A²=2B+2−h gives wv=±1 and w²−h/w²=4−h or −h. In either case w² is a positive integer square (it is a rational root of a monic integer quadratic). The left side is 1−h for w²=1, and is strictly greater than 4−h for w²≥4. Neither value on the right is possible.

Otherwise a≥5 and (1) gives h=Y²H, where H=(a⁶−Y²)/(a²Y²−1) is a positive integer: the denominator is nonzero and coprime to Y. In particular

    (a²+1)Y² ≤ a⁶+1,    Y<a²,    H≤2a⁴/Y².

In the basis 1,sqrt(−H), B=±(aY+a sqrt(−H)). Matching A²=2B+2a⁴−Y²H gives wv=±a and w²−a²H/w²=±2aY+2a⁴−Y²H. Again change the sign of A if needed so that w is a positive integer, by the same monic quadratic argument. Put Q=a³±Y with the same sign. Equation (1) yields a²Y²H=a⁶−Y²+H, and substitution gives

    (aw−Q)(aw+Q)=H(a⁴−w²)/w².                          (2)

The increasing function a²w²+H−Ha⁴/w² takes the value Q² strictly between w=a² and w=Q/a, in either order. Hence a²/2<w<3a²/2 and |w−a²|<Y/a. The right side of (2) has absolute value less than 12YH/a³≤24a/Y<a³ for a≥5. Its left side has absolute value >a³: the first factor is a nonzero integer and both aw and Q exceed a³/2. This contradiction completes the odd-seed case.
