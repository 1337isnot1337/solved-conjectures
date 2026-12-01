# How many terminal primes permit long bounded-gap chains?

Fix a positive starting residual numerator $c_0$ and a finite alphabet $D$ of positive gaps. For every fixed length $h\ge1$, the number of initial terminal primes $p_0\le X$ admitting $h$ successive two-prime replacements with gaps in $D$ satisfies

```math
\#\{p_0\le X:\ h\text{ such steps exist}\}
\ll_{c_0,D,h}\frac{X}{(\log X)^{2h+1}}.
```

The bound is unconditional, also if one counts all terminal equations regardless of whether the prefix is genuine. For infinite chains it gives an upper bound with every fixed logarithmic exponent. It makes no recurrence assumption on the chosen gaps. The constants can depend on the exponent.

**Proof.** Fix one word $d_0,\ldots,d_{h-1}$. The sequence $c_{i+1}=1+d_i c_i$ is then fixed independently of the seed. With $P_0(t)=t$, define the rational-coefficient polynomials

```math
U_i(t)=P_i(t)+d_i,\qquad
P_{i+1}(t)=\frac{(c_iP_i(t)-1)U_i(t)+1}{c_{i+1}}.
```

For a successful seed $t$, every one of $P_0,U_0,P_1,U_1,\ldots,P_{h-1},U_{h-1},P_h$ is a positive prime at $t$. The polynomials $P_i$ and $U_i$ have degree $2^i$ and the same positive leading coefficient, by induction. In each equal-degree pair the constant shift is nonzero. Therefore the list has $2h+1$ mutually nonproportional, nonconstant polynomials.

Take a common denominator $M$ of their coefficients. Partition integer inputs into progressions $t=a+Mn$. An integer value at any input in a progression implies integrality at all inputs of that progression, since the polynomial increments are integers. Discard the residue classes on which some form is nonintegral. On a surviving progression all substituted polynomials have integer coefficients: the constant terms are integers, and each nonconstant binomial-expansion term contains a factor $M$. Affine substitution preserves degrees and nonproportionality.

If a substituted polynomial has content greater than one, it takes prime values only finitely often. The same holds if a primitive polynomial factors over the rationals into two positive-degree factors, by Gauss's lemma and the growth of both factors in absolute value. Otherwise all $2h+1$ substituted polynomials are primitive, irreducible and mutually nonproportional. If a fixed prime divides their product at every input, successful tuples occur only when one of the polynomials equals that prime, again finitely often. In the remaining case the standard upper-bound sieve for simultaneous prime values gives the asserted order on the progression. Sum over the finitely many residue classes and words. [Bordignon and Lee, upper bound for simultaneous prime polynomial values](https://arxiv.org/abs/2211.11012)

If $c_0=1$, [the dynamical obstruction](recurrent-gaps.md) already rules out every infinite bounded recurrent schedule individually. The sieve bound also controls nonrecurrent schedules in aggregate. It leaves open exceptional seeds and the full infinitude question.
