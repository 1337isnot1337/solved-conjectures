# Complete the 2-adic valuation in the power-progression route

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). This settles the valuation case left out of [the preceding mixed-difference note](dot1-power-progression-exact-valuations.md): the progression's common difference need only be even, not a multiple of four. The formulas are necessary for collisions and do not provide an avoiding progression.

Let a<b<c<d be positive primitive bases with a^e+d^e=b^e+c^e, all congruent modulo 2. They are all odd. Write h=b−a, l=c−a, s=a+h+l, δ=s−d, and t=a+(h+l)/2. Then:

* **Odd e:** v₂(δ)=v₂(h)+v₂(l)+v₂(e−1)+v₂(t).
* **Even e:** one of s−d and s+d has 2-adic valuation 1, and the other has valuation v₂(h)+v₂(l). Equivalently d≡±s mod 2^(v₂(h)+v₂(l)), with that same sign failing at the next power.

## Mixed difference at odd exponent

Set H=h/2 and L=l/2 and A=H+L, B=H−L. Then A²−B²=hl. Centering the mixed difference gives

    M = s^e−(a+h)^e−(a+l)^e+a^e
      = 2 ∑_(1≤j≤J) binom(e,2j) t^(e−2j) (A^(2j)−B^(2j)),
      J=(e−1)/2.

If t is odd then A,B are both even. After division by hl, the term j=1 (including the outside 2) has valuation v₂(e−1). For j>1 use

    binom(e,2j) / binom(e,2) = binom(e−2,2j−2) / (j(2j−1)).

The factor (A^(2j)−B^(2j))/(A²−B²) is a sum of monomials each divisible by 2^(2j−2). Thus j>1 has strictly larger valuation.

If t is even then A,B are both odd. The valuation of (A^(2j)−B^(2j))/(A²−B²) is exactly v₂(j) by the difference-of-powers valuation for odd squares (both are 1 mod 8). The coefficients also satisfy

    j binom(e,2j) = (e/2) binom(2J,2j−1).

The last binomial is divisible by 2J in the 2-adic sense because its complementary index 2J−2j+1 is odd. Therefore every j<J has valuation strictly larger than j=J, which attains v₂(e−1)+v₂(t) after division by hl and inclusion of the outside 2. In either case the first formula now follows from M=s^e−d^e: at odd exponent the latter has the same 2-adic valuation as s−d.

## Mixed difference at even exponent

In the uncentered expansion the leading term e(e−1)a^(e−2)hl has valuation v₂(e)+v₂(h)+v₂(l). For a higher term h^j l^k, the extra factors of 2 from h and l relative to hl absorb all possible losses from j!k!, since v₂(j!k!)≤j+k−2. Its relative numerator also contains e−2, which is even; if e=2 there are no higher terms. Thus the leading term determines the valuation. On the other hand, the difference-of-powers formula for odd s,d gives

    v₂(s^e−d^e) = v₂(s−d)+v₂(s+d)+v₂(e)−1.

Exactly one of the two signed differences is 2 modulo 4, proving the second formula. The sign with high valuation really can differ from the real positive branch, so the odd-prime gap-size bound cannot be extended to even e at the shallow prime merely by treating δ as the highly divisible difference.

The companion script checks 146,016 mixed differences with even h,l, covering both parities of t and both exponent families.
