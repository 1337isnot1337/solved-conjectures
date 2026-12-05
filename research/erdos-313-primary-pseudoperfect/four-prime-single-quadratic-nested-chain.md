# The remaining one-quadratic pattern is a nested defect chain

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This characterizes the remaining (1,2,4,8) polynomial shape and distinguishes irreducible prime-producing polynomials from an iteration on actual primary pseudoperfect seeds.

For successive candidates p,q,r,s and seed t, put D=tp and V=Dq. Every (1,2,4,8) positive rational-polynomial identity is

    p=t+d, q=(D+h)/d, r=(V+c)/h, s=(Vr+1)/c,

with positive rational constants d,h,c. Indeed the [shape proof](four-prime-rational-shape.md) gives the first two formulas with d,h>0, and the exact norm reads (hr−V)(hs−V)=V²+h. Since hs−V has degree eight, hr−V must be constant; it is eventually positive as the norm and hs−V both are. Setting c=hr−V proves the formulas. Conversely these formulas telescope. If they are integral at any positive integral seed giving distinct coprime primes, the constants are integers, recovered as p−t, dq−D, and hr−V.

This description is a composition in the sense of the [port composition law](https://arxiv.org/html/2605.21518v1#S6), with successive defects d,h,c,1. It need not be a composition of shorter extensions that return to a primary pseudoperfect number between steps. At the polynomial identity level, a proper nonempty sub-block that fills defect 1 must be a prefix: omitting the next candidate at the first missing position leaves a residual of order t to the negative degree of that candidate, while all remaining reciprocal terms have strictly higher degrees. If no subsequent candidate is used, this simply tests the corresponding prefix. For an actual prefix, returning to defect 1 is equivalent to d=1, h=1 or c=1 at its respective length. This prefix conclusion is about polynomial identities, not accidental sub-blocks at a single evaluation.

## Same residue mod 4 at an even seed

At an even seed all four primes are odd, so d,h,c are odd. The congruences

    t² ≡ −h (mod d),    D² ≡ −dc (mod h),    V² ≡ −h (mod c)

all have unit square residues. Indeed gcd(d,h)=1 comes from h=dq−D and gcd(t,d)=1; gcd(V,h)=1 follows from gcd(D,h)=1 and gcd(q,h)=1. Then c≡−V (mod h) gives gcd(h,c)=1, and cs=Vr+1 implies gcd(c,V)=1. The displayed middle congruence follows from dV=D(D+h); the last follows from the norm. We do not need gcd(d,c)=1.

Multiply the three Jacobi symbols of these congruences and apply reciprocity to (h/d)(d/h) and (h/c)(c/h), interpreting denominator 1 as usual. If e(x)=(x−1)/2 mod 2, the resulting exponent of −1 is e(h)+(1+e(h))(e(d)+e(c)). It must vanish, so h≡1 (mod 4) and d≡c (mod 4). The formulas then give all four candidates congruent to d (mod 4) when t≡0, or to −d (mod 4) when t≡2.

## A genuinely non-prefix example on a general port

Take t=36, d=5, h=569, c=25. This gives the exact prime vector (41,409,1061,25620349), with all primalities verified by trial division to square root. For each nonempty subset B of the four primes, test the integer product of its primes minus 36 times the sum of the products omitting exactly one prime. The resulting 15 integers, in bit-mask order, are

    5, 373, 569, 1025, 3829, 381029, 25, 25620313,
    128100269, 9556375453, 14577374897, 26260819529,
    98098750285, 9762080336957, 1.

Only the full block fills defect 1, even allowing all reorderings. However 36 is not primary pseudoperfect, so this does not furnish a new primary pseudoperfect number.

For the same constants, all four rational polynomials are irreducible over Q. To verify, clear denominators using the monic numerators t+5, Q=D+569, R=DQ+125, S=DQR+14225. For a monic polynomial F of degree n=2,4,8 over the indicated prime field, the remainders of t raised to p^(n/2) minus t are respectively 1 for Q mod 2, 1 for R mod 2, and 14+17t for S mod 19. Each is coprime to F; the remainders of t raised to p^n minus t are zero in all three cases. These are the finite-field irreducibility tests (n is a power of two).

They are simultaneously admissible as integer polynomials on t=36+Lx with L=(5²·569·25)². The denominators of all four formulas divide 5²·569·25, so substituting this t gives integer coefficients, and at each prime dividing L the values stay fixed modulo that prime. None of the prime values at x=0 is 5 or 569. At each other prime ≤15 the same point avoids all roots. At each prime >15 not dividing L, the leading coefficients remain units and the sum of all four degrees is 15, so some residue avoids all roots. This gives a genuine admissible non-prefix polynomial template on a general port. Simultaneous prime values, even if proved for infinitely many unrestricted t, would not establish infinitely many starts that are already primary pseudoperfect. Iteration on actual seeds remains the missing step.
