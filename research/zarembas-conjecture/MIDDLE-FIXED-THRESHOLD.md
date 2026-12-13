# Zaremba's conjecture: a fixed-threshold bound at digit six

**Status:** partial theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis. No resolution or priority claim. It upgrades [the tail estimate](MIDDLE-DIGIT-TAIL.md) in a different regime: the cutoff here is the fixed value 6, not a growing power or logarithm.

Keep the modulus class, cap-five arms at $Q=c^{0.2505}$ and selected witness set $S$ of [the repeated-factor composite theorem](COMPOSITE-REPEATED-FACTORS.md). For every sufficiently large such $c$, a proportion $1-O(c^{-0.005})$ of $S$ has fewer than $0.26\log c$ middle digits at least 6. The product-of-digits estimate alone permits $0.499\log c/\log 6>0.2784\log c$ violations. Both statements can be true with a violation in every witness; neither gives an all-cap-five fraction.

**Orient a putative exception.** Put $r=\lceil0.13\log c\rceil$. As in the previous tail argument, charge each violating digit toward the end with smaller preceding continuant. That continuant satisfies $q\le\sqrt{c/6}$. A fraction with at least $2r-1$ violations has $r$ charges in one orientation. Fix that orientation and $r$ selected positions beyond its initial stop word. Directly before the last selected digit there are $r-1$ earlier selected bad digits and $k$ other digits. The prefix continuant is at least $Q$ times the product of the $r-1$ earlier selected digits. This follows from the continuant recurrence, which multiplies the current continuant by at least the appended digit.

There is also a lower bound using the lengths of the interspersed runs. With $\gamma=(1+\sqrt5)/2$, the linear functional $\mathcal L(u,v)=u+v/\gamma$ on a pair of consecutive continuants changes on appending $a$ by the factor
```math
 (a+1/\gamma+x)/(1+x/\gamma),\qquad x=v/u\in[0,1].
```
For $a=1$ it is $\gamma$ exactly; for all $a\ge1$ it is at least $\gamma$ by monotonicity in $a$. For $a\ge6$ it is at least $1+6/\gamma$ by taking $a=6$ and the minimum at $x=1$. The initial functional is at least $Q$, and the final functional is at most $(1+1/\gamma)\sqrt{c/6}$. Consequently
```math
 k\log\gamma+(r-1)\log(1+6/\gamma)
 \le 0.2495\log c+O(1).
```
The index of the last selected digit after the stop word is $k+r$. The inequality puts all $r$ selected indices among the first $\lfloor0.231\log c\rfloor$ indices for all sufficiently large $c$ (limiting coefficient at most $0.23003$). The choices are at most $\exp((0.1584+o(1))\log c)$, by the binomial entropy bound at $L/\log c=0.231$ and $r/\log c=0.13$.

**Charge a digit moment, not just frequency.** For any fixed set of the selected indices, the product of the earlier selected digits is at most $c^{0.2495}$, since the prefix continuant before the last is at most $\sqrt{c/6}$. The conditional Lebesgue probability of a digit $a$ after any completed prefix is at most $2/(a(a+1))$, by the cylinder derivative formula. Put
```math
 B_4=\sum_{a\ge6}\frac{2}{a(a+1)}(6/a)^4<0.09.
```
The last inequality follows by summing through 40 and bounding the rest by $`\int_{40}^\infty 2\cdot6^4 x^{-6}\,dx`$ (the resulting rational is less than $0.08616$). On the restrictions on the earlier selected digits, the product weight $\prod(6/a)^4$ is at least $6^{4(r-1)}c^{-0.998}$. Iterating the conditional moment bound, the relative length of the selected event inside any given stop cylinder is therefore at most
```math
 c^{0.998}6^{-4(r-1)}B_4^{r-1}.
```
This upper bound may ignore the conditional probability of the last digit itself. The event used for the grid count still restricts its final tail to $[0,1/6]$ and retains the upper bound $q\le\sqrt{c/6}$. Its intervals consequently have lengths at least $1/(24q^2)\ge1/(4c)$, so their denominator-$`c`$ grid counts are at most five times $c$ times their lengths. The preceding moment bound controls their total length by enlarging the selected event. As before, the canonical reversed orientation is the ordinary inverse for these witnesses, and closing interval endpoints only overcounts.

The union of starting stop cylinders has length $O(Q^{-2(1-w)})$. Sum over both charge directions and the index choices. Dividing by the lower bound $`\#S\gg\varphi(c)Q^{-4(1-w)}`$, the bad proportion is at most
```math
 \frac{c}{\varphi(c)}\,Q^{2(1-w)}
 c^{\,0.1584+0.998-0.52\log 6+0.13\log(0.09)+o(1)} .
```
The exponent on the final factor is less than $-0.0883$ before the $o(1)$ loss (use $\log 6>1.7917$ and $\log(0.09)<-2.4079$). The exponent in $Q^{2(1-w)}$ is less than $0.08175$, and $c/\varphi(c)=c^{o(1)}$, so the stated $O(c^{-0.005})$ follows. At most $2r-2$ violations remain, which is less than $0.26\log c$. The short proof matters only at the large-deviation end of the fixed-threshold count; it does not force zero violations.

The comparison with [Aistleitner–Borda–Hauke](https://arxiv.org/abs/2210.14095) is about fixed-denominator statistics, not an attribution of the two-arm bound to that paper. The argument is an elementary cylinder moment calculation plus the previously established two-arm lower bound. Earlier resolution or priority for this exact restriction was not verified.
