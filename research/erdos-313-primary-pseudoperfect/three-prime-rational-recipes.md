# Exact three-prime extension recipes and a repeated-step obstruction

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). This is a classification of a construction framework, not a restriction on all solutions of the conjecture.

## Rational-function recipes of width three

Suppose three rational functions over the rationals give the new primes in exact three-prime whole-number extensions at infinitely many positive integer seeds t. The functions, after reordering, necessarily have this form for fixed positive integers d,h:

```math
 p=t+d,\qquad T=t(t+d),\qquad
 q=\frac{T+h}{d},\qquad s=\frac{Tq+1}{h}.
```

Conversely these identities, for any such d,h, satisfy the exact extension equation as rational functions. If all three values at a genuine seed are distinct integral primes and exceed the seed, they give a genuine extension. This includes the published extension from 6 to 47058 at (d,h)=(5,49).

First, a rational function taking integer values at infinitely many distinct positive integers is a polynomial. Polynomial division writes it as a rational polynomial plus a proper rational function tending to zero. The polynomial values at integers lie in a fixed rational lattice, so the proper part must vanish at all sufficiently large integral hits and hence identically. The three functions must be nonconstant because each new prime exceeds t at every genuine extension. They have positive leading coefficients. The exact identity at infinitely many points holds as a polynomial identity.

The sign argument from [the integral-polynomial analysis](polynomial-extensions.md#the-forced-linear-and-quadratic-factors) also works over the rationals before the constant-term argument is used. All factors are positive on the nonnegative axis: at their largest nonnegative real zero T_0 the extension polynomial is −T_0 times the positive product of the other factors, not one. No two factors share a root. At a negative real zero the product of the other factors has positive sign. Moving left from zero, it is therefore impossible for a second factor to become negative while one is already negative. In particular at most one factor has odd degree. Dividing the extension equation by the full product and taking t to positive infinity forces a linear factor, whose slope must be one. Its positive constant term d is an integer from the integer hits.

After removing t+d, the remaining two factors satisfy

```math
 (dq-T)(ds-T)=T^2+d .
```

For every positive integer d, the quartic on the right is irreducible over the rationals. In the translated variable x=t+d/2 it is the positive polynomial (x squared minus d squared over four) squared plus d. A factorization can only be into monic quadratics. Vanishing of the cubic coefficient makes the linear terms opposite. If both were zero, they would give a factorization in x squared of a quadratic with negative discriminant. Otherwise the zero linear coefficient forces equal constant terms, so the constant value of the quartic is a rational square. This would make d to the fourth plus 16d an integer square. For d at least eight it lies strictly between the squares of d squared and d squared plus one, and the values 17, 48, 129, 320, 705, 1392 and 2513 for d=1 through 7 are nonsquares. Hence one difference is a positive constant h, which is again an integer at an integral hit. The formula for s now follows from the two-prime equation. Positivity of the difference follows because the remaining positive contribution of the other prime and the product reciprocal makes the reciprocal of q strictly less than d/T. The argument classifies recipes with infinitely many genuine specializations without assuming that such a family of genuine seeds exists. It also applies if the identities hold at infinitely many even synthetic integer seeds with all candidate values prime.

The nonstandard pair (5,49) is not sporadic in the sense of a fixed local divisor. On the progression t=6 modulo 2940 the three polynomials in the progression variable have integral coefficients and degrees 1, 2, 4. They are irreducible: the quadratic discriminant is negative, and after translating the quartic's variable by 5/2, the constant term of its monic numerator is negative, ruling out any factorization with opposite nonzero linear terms. Even quadratic factors would require the discriminant 49 squared minus 20 to be a square, which it is not. A linear factor would be paired with its negative in the even quartic, also giving an even quadratic factor; its constant term is nonzero. At primes dividing 2940 or of size at most seven, the witness t=6 gives 11, 23, 31, all units. At other primes the nonzero product polynomial has degree seven and cannot vanish identically. Thus there is no local obstruction to a single prime triple on this progression. This does not give infinitely many genuine seed solutions, even if the prime tuple conjecture is assumed.

## Iteration with first gap five

The one-step result does not imply that its recipe can repeat. Write the next seed as n'=Tqs. For d=5 assume the three candidates must be units at 5 at each step, in addition to being integral there. In an exact positive extension with new primes above 5 this is necessary. For any two consecutive steps with both h parameters 4 modulo 5, integrality forces n squared and the next seed squared to be 1 modulo 5. Modulo 5 the formulas give q+s=4 and n' = 4q squared minus q. The two nonzero candidate requirements leave q congruent to 1, 2 or 3. Only q=2 produces n' with square 1, so both q and s must be 2 modulo 5, and n'=4 modulo 5.

With q=2 modulo 5, the first step has T=10−h modulo 25. In the formula n'=Tq(Tq+1)/h modulo 25, varying q by five has no effect: T is fixed modulo 25 and the derivative in q is zero modulo 5. Therefore

```math
 n'\equiv18-h\pmod{25}.
```

For example, writing h=4+5a gives T=6−5a modulo 25, and substituting q=2 gives the displayed value. A third admissible step forces the second q to be 2 modulo 5 also. If h' is the second step's parameter, this demands h' congruent to 10−n'(n'+5), giving

```math
 h'\equiv3h+7\pmod{25}.
```

The transition on the five classes congruent to 4 modulo 5 has one fixed class 9 and the cycle 4,19,14,24,4. Any chain using gaps d=5 and h parameters from a menu of this kind, omitting class 9 and at least one of the cycle classes, has length at most four. In a chain of length at least five the parameters at positions one through four would have to follow the transition. In particular no fixed h=49 recipe has three successive prime steps from any seed. From the actual seed 6 it already fails at the next step because 47058 is 3 modulo 5. For comparison, the residues h=4 and 14 modulo 25 already kill the second step via a coordinate divisible by 5; residues 19 and 24 allow two 5-adic steps but not three. These statements concern the single place 5, not actual prime existence.

The fixed class really can escape every finite-place test. Take (d,h)=(5,109). At 5 the residue class n=9 modulo 25 is invariant, with q and s both units, by the same formulas. At 109 set T=n(n+5), regard q=(T+109)/5 as a polynomial over the 109-adic integers, and put P=Tq(Tq+1). At n=45 modulo 109 one has T=70, T squared plus 5 is zero, and Tq=−1. The derivative of P−109n is then −2T(2n+5)/5, a unit. Hensel lifting supplies a 109-adic fixed point of n maps to P/109. All three candidates are units there: p and q are units because T and Tq are, and s is a unit because the next seed is the same unit n=Tqs. At any prime outside 5 and 109 the class n=0 modulo that prime produces only unit candidates and returns to the same zero class. For any finite list of tested primes and any prescribed number of steps, impose these classes by the Chinese remainder theorem. At denominator primes take enough precision to preserve the fixed point or invariant class; each division loses at most one digit, so this is finite. The resulting ordinary positive integers have integral candidates throughout the chosen finite iteration and avoid the tested prime divisors. At 2 they may even be chosen 2 modulo 4: with h=109 and d=5 that residue is preserved and gives three odd candidates. No conclusion is drawn about infinitely many successive prime triples or about the resulting seeds being primary pseudoperfect.

**Checks and scope.** Exact modular checks examined 31,200 initial residue cases for up to four steps at powers of 5 across the fixed and cycling h classes and the examples 49 and 109. The algebraic proofs above do not rely on the enumeration. The base factorization is Wang's [last-two-prime method](https://arxiv.org/html/2605.21518v1#S15); the known prime extension is in [Butske–Jaje–Mayernik's classification](https://doi.org/10.1090/S0025-5718-99-01088-1). Neither finite-place testing nor the classification handles arbitrary prime supports in #313.
