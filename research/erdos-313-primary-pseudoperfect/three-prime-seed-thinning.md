# Seed thinning and attracting congruences for three-prime recipes

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). Use the [two-parameter exact recipes](three-prime-rational-recipes.md) with first gap d, second gap parameter h, and successor G(t)=Tqs:

```math
 T=t(t+d),\qquad q=(T+h)/d,\qquad s=(Tq+1)/h .
```

## Every fixed first-gap-five recipe has a thin seed set

For each fixed positive integer h, the number of positive integers t at most X that can start an infinite integral orbit of the (5,h) recipe, with new candidates coprime to the denominator primes at every step, is

```math
 O_h\!\left(X^{\log 2/\log 5}\right).
```

This bounds in particular the genuine primary pseudoperfect seeds allowing infinitely many prime extensions of that fixed type. Such an orbit necessarily avoids the denominator primes in its new factors: if one enters the seed then the next integral step fails at that prime. At 5, any seed divisible by 5 would give the composite candidate t+5, and if h is also divisible by 5 and t is a unit then q is not integral. In the stated integral-orbit count, the candidate t+5 being a unit already ensures t is a unit at 5. Thus assume 5 does not divide h. Also h is odd whenever the recipe is integral over the ordinary integers, because h divides T squared plus 5 and T=t(t+5) is always even.

At 5, the current seed must satisfy t squared congruent to −h. Thus h is 1 or 4 modulo 5. If h is 4, the [modulo-25 transition](three-prime-rational-recipes.md#iteration-with-first-gap-five) requires h to be 9 modulo 25 for an infinite repetition.

If h is 1 modulo 5, write T=5q−h. Reducing the successor as a polynomial in q gives G=q squared minus q modulo 5. A continuing step must give a successor of residue 2: the unit candidate values of q are 2,3,4 (the value 1 makes s zero), and their outputs are respectively 2,1,2, while an input needs residue 2 or 3. For a fixed target residue z=2 modulo 5 specified to precision 5 to the power j, the q branches 2 and 4 lift uniquely to that precision, because the derivative 2q−1 is nonzero at both. For each lifted q, solving t(t+5)=5q−h lifts uniquely to precision 5 to the power j+1 for each of the two starting t signs, by the derivative 2t+5. At all noninitial stages only the sign t=2 is available. Iterating backward, requiring k steps and a final successor 2 modulo 5 gives at most twice 2 to the power k initial classes modulo 5 to the power k+1. Stopping when this modulus reaches X proves the claimed bound in this case.

For h=9 modulo 25, find a thin place among primes dividing h. Let p to the power e exactly divide h. Since p is not 5, the numerator polynomial P(t)=Tq(Tq+1) has coefficients integral at p. A valid input t has unit T and satisfies T squared plus 5 equal to zero modulo p. At any simple root modulo p of T squared plus 5 the derivative of P is also a unit, since Tq is −1 there and the derivative of Tq is twice T times (2t+5) divided by 5. Consequently each target class z modulo p to the power j has at most one preimage for each admissible simple root, modulo p to the power j+e, by lifting P(t)=hz. If all allowed input roots are simple and there are at most R of them, k steps admit at most R to the power k classes modulo p to the power ek. Thus the seed exponent is at most log R divided by e log p; when R=0 no step is possible.

The only odd primes at which a unit root could be nonsimple are 3 and 47. Indeed the critical input is t=−5/2, giving T=−25/4 and T squared plus 5 equal to 5 times 141 divided by 16. If such a prime divides h to exponent at least two, the critical root cannot lift even to the square of the prime: T is constant modulo that square on the critical input class, and 141 is divisible by the prime only once. Thus if h contains 3 or 47 to exponent at least two, one can use that place with at most four roots; at 3 there are no surviving roots at all, and at 47 the resulting exponent is below the target bound. If h is composed only of 3 and 47 to exponent at most one, it is 1,3,47 or 141, none of which is 9 modulo 25.

Otherwise h has a prime divisor outside 2,3,5,47. If it is at least 29, then R is at most four and the exponent is at most log 4 divided by log 29, strictly below log 2 divided by log 5. At the remaining candidates 7,11,13,17,19,23, exact reduction of T squared plus 5 gives respectively 2,0,0,0,0,2 roots, so the desired bound also holds. For h=109 specifically, the only two roots are 45 and 59 modulo 109. This gives the stronger exponent log 2 divided by log 109, despite the existence of arbitrarily long finite congruence runs.

## A route to open basins, reduced to two square divisibilities

Suppose d and h are positive odd coprime squarefree integers. Consider the particularly simple open-basin construction in which at each prime dividing d we use the critical q class and return to it every step, and at each prime dividing h we use the critical t class and return to it every step. This construction works if and only if

```math
 d^2\mid 16h^3+1-12dh,\qquad h^2\mid d^3+16-12dh .
```

If both congruences hold, every sufficiently large ordinary integer in a certain arithmetic progression starts an infinite exact *integral* orbit, with all three candidate values units at all denominator primes. This would still give no assurance of primality. These are conditions for this specified critical fixed-class mechanism, not necessary conditions for arbitrary recurrence or for noncritical or mixed itineraries.

For a prime p dividing d, express T=dq−h. The critical q class is 1/(2h) modulo p since the reduced successor is hq squared minus q. On that entire q class the successor is −1/(4h) modulo p squared: substitute q=1/(2h), note that varying q by a multiple of p has no effect modulo p squared by the derivative, and discard the term with d squared. Stability is exactly that this output yield the same q residue, equivalently that the output satisfies t(t+d)+h=d/(2h) modulo p squared. Substitution gives the first displayed divisibility at p squared. When it holds, choose the input seed −1/(4h) modulo p squared. Both q and s are units there, each 1/(2h) modulo p.

For a prime p dividing h, the critical class is t=−d/2 modulo p. Then T is −d squared over four modulo p squared, independent of the lift. Write X_0=Tq, so X_0=d cubed over 16 minus dh/4 modulo p squared. Having an integral s requires X_0+1 to be zero modulo p. The successor X_0(X_0+1)/h is then −d/2 modulo p exactly when X_0(X_0+1)+dh/2 is zero modulo p squared. Using X_0=−1 modulo p reduces this to the second displayed divisibility at p squared. Conversely that divisibility implies the necessary X_0=−1 modulo p. The output class forces s to be a unit. Choose the input seed −d/2 modulo p, which is invariant. Combine these independent choices by the Chinese remainder theorem; no denominators remain outside these places.

For comparison, 3 cannot be a factor of either parameter of a fixed repeatable unit recipe, even when the other primes behave well. If 3 divides d, an input unit root requires h=2 modulo 3. Among the q classes the only one returning a unit output and avoiding nonunits is the critical q=1. When 3 divides d exactly once, stability modulo 9 would require the first displayed expression to vanish modulo 9. Instead 16h cubed plus one is 3 modulo 9, since h cubed is −1 modulo 9, and the mixed term is zero. If d is divisible by 9, the first output is still −1/(4h) modulo 9 and cannot even satisfy t squared plus h congruent to zero modulo 9. If 3 divides h, then d=2 modulo 3 and the only possible input is critical, t=−d/2 modulo 3; the second expression is 6 modulo 9. This forbids returning when h contains one factor of 3 and, by the same critical-root calculation, already forbids the first step when h contains two factors of 3. These arguments assume the input and prime candidates are units at 3.

Direct residue checks verified each critical-class equivalence in 2,120 parameter cases at primes through 31. An exact divisor scan over squarefree d=1 modulo 4 through 50,000 and all squarefree h=1 modulo 4 satisfying the necessary h divides d cubed plus 16 found only (d,h)=(1,1) for the two square divisibilities, among 63,212 coprime pairs screened. The scan factors d cubed plus 16, forms all squarefree divisors, and evaluates the two displayed remainders. There is no bound on h in that finite-d scan, but there is no inference about larger d. This is one possible construction route only. The simple-root counting argument adapts [earlier two-prime counting](whole-seed-iteration.md#exact-count-of-admissible-residue-classes) to the larger recipe; it neither gives a bound for adaptive choices of both gaps nor proves infinitude or finiteness in the original problem.
