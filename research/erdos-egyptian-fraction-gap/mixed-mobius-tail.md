# Mixed Type II Möbius tail via a second moment

Status: partial research for Erdős #287, issue #238. This bounds one absolute error in [Peng, §5.3, Lemma 5.7](https://hexagonmath.org/pdf/2612.00039v1#page=16), not the signed Type II estimate, finite reduction as a whole, or the conjecture.

## Tail lemma

Write `C = 4(k-2)+2^J`, where `J` is the (fixed) divisor power of the main-modulus coefficient. For fixed `m,s`, let the second column be the reciprocal-modulus term with unit condition on its short variable. Replace its long-variable unit indicator by the sum of Möbius terms `u | (m,qr)`, `u <= Y`. Take `L` so that `sum_n |beta_n| <= LV phi(s)/s` for all retained `s`. Then the pointwise absolute difference is bounded by
`
 (L V/s) * E(X,C) * T_Y(m),
 E(X,C) = product_{p<=X}(1+C/(p-1)),
 T_Y(m) = sum_{squarefree u|m, u>Y} C^omega(u)/phi(u).
`
Here `q,r` are coprime squarefree integers built from primes at most `X`, both coprime to `s`; we can drop other support restrictions for this upper bound. The auxiliary weight after summing its labels is bounded by `[4(k-2)]^omega(q)` and the other weight by `(2^J)^omega(r)`. The definition of `L` absorbs `s/phi(s)`. No short-class concentration or cancellation is required.

Indeed, for each prime of `u` choose whether it divides `q` or `r`, giving `C/(p-1)`; the other primes have that same weighted choice or can be absent. The unit restriction on the short variable can only lower the absolute sum.

For real `H,Y >= 1` one has
`
 sum_{m<=H} T_Y(m)^2
 <= (H/Y) * product_{p<=H} (1+2C/(sqrt(p)(p-1))+C^2/(p-1)^2)
 <= (H/Y) * exp(16C).
`
Use `1_{u>Y} <= sqrt(u/Y)`, expand the square and count multiples of `lcm(u,u')` by at most `H/lcm(u,u')`. The three nontrivial choices at each prime are singly on either side, or on both. For the last inequality, take integer `C >= 1`. At primes up to `2C`, each Euler factor is at most `(1+2C/p)^2`. Bounding by all integers through `2C` gives at most `binom(4C,2C)^2 <= 2^(8C)`. Above `2C`, the logarithm of the product is at most
`4C sum_{n>2C} n^(-3/2)+4C^2 sum_{n>2C} n^(-2) <= 4sqrt(2C)+2C`.
These two bounds sum to less than `16C` in the logarithm. In particular the long-variable tail need not be bounded separately at each `m`.

## Insert into the mixed term

Let `M_b,V,S'` be the long, short and shared-modulus scales; put `R_* = M_b V^2 / S'`. Suppose the long majorant is bounded by a constant and supported on `m<=H`; rescaling by the denominator of the main residue can change `H/M_b`, so retain that ratio. Write `A(m,s)` for the absolute actual column. If the one-column estimate is `sum_{m,s} A(m,s)^2 <= R_* K_actual`, Cauchy gives an absolute mixed error at most
`
 O(R_* sqrt(K_actual H/M_b) L E(X,C) exp(8C) / sqrt(Y)).
`
Here the sum in `s` is over a dyadic block `[S',2S']`, and `sum_s s^(-2) <= 2/S'`. The log of `E(X,C)` is at most `C(1+3 log(1+log X))` by the reciprocal-prime bound used by Peng (or use any explicit Mertens upper bound). For fixed `J` and `X<=x^{O(1)}` this is `O_J(k log(2+log x))`. With the earlier simultaneous labelled-column estimate to control `K_actual`, the arithmetic cost of the Möbius tail can be absorbed when its log and `log(H/M_b)` are small compared to `(log x)^(1/16) = log Y`. This says nothing about replacing `Y` or changing the starting scale of the full theorem.

The normalized unrestricted short sum can be bounded directly for `|beta_n| <= (2+log x)^8 tau(n)^8`: on `n<=2V`, use `tau(n)^8 <= tau_{256}(n)` and `sum_{n<=2V} tau_{256}(n) <= 2V (1+log(2V))^255`, by counting the first 255 factors. For the totient ratio, even a polynomial in `2+log x` suffices, from the reciprocal-prime sum when `s<=x`. This uses no maximum of a divisor function raised to a power growing with `k`.

## Budget split still needed

- The above only truncates the mixed unit indicator. Completing the frequency-zero reciprocal model and restoring compatibility of the two actual columns still require separate estimates.
- Type I's fixed `(r_1'r_2',det)` multiplicities (§5.2), Type II's fibre `n_1|c` and fixed `(q_1nn',q_2,w)` multiplicities (§5.3), and the spectral level divisor count (Appendix B) are different pointwise uses of (11). They involve a bounded number of factorizations of integers of size `x^O(1)` when the small rescalings are controlled. Root-label factors must be accounted for separately; they cannot be silently paid by this mixed-moment bound.
- The preliminary power-removal step in §5.1, the small-sieve coefficient bounds, the full compatible-class transitions, and the spectral estimates have not been re-budgeted end to end. No cutoff or status change follows.

## Exact arithmetic sanity check

For H in {24, 63, 120}, C in {1, 2, 4, 9, 25}, and Y in {1, 2, 3, 5, 8, 13, 21}, direct summation over m matched the independently collapsed double sum with floor(H/lcm(u,u')) in all 105 cases. Each was also below the rational upper bound obtained by replacing that floor by H/lcm and multiplying by (u+u')/(2Y), which is a looser rational version of the square-root majorant. This only tests finite divisor identities, not the analytic error budget.
