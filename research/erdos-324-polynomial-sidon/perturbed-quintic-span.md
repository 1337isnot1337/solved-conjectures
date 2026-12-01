# Short-interval bounds for X⁵ + 2X

[Erdős #324 research](README.md) · [Fixed-gap curves](fixed-gap-curves.md) · [Issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

For any nontrivial pair-sum collision of $`X^5+2X`$ at nonnegative integers, let $`u,v`$ be the outer sum and gap. Then $`v\gg u^{3/5}`$. If the difference of the two pair sums is fixed, then for every fixed $`C\gt0`$ there are only finitely many such collisions with $`v\leq C u^{7/10}`$. The proof uses two exact discriminants and integer separation of their square roots. Collisions over larger spans remain possible.

## The first discriminant

Order the four distinct inputs. Strict increase pairs the outer and inner inputs, and strict convexity makes the inner sum greater. Since $`X^5+2X\equiv X\bmod2`$, write that sum as $`u+2a`$ with $`a\gt0`$ integral, and write $`q`$ for its gap. Put $`t=u+a`$, $`z=q^2`$, and $`r=v^2-q^2-at`$. For $`F(U,Z)=U^5+10U^3 Z+5U Z^2`$, the collision becomes
```math
F(t-a,z+at+r)-F(t+a,z)-64a=0 .
```
Indeed $`F`$ is sixteen times the sum of the fifth powers for the specified sum and gap, and the difference of the linear terms supplies $`64a`$.

We work with $`v=o(t)`$, since the bounds are immediate outside the short-interval ranges under consideration. Comparing $`(u+2a)^5-u^5\geq10au^4`$ with $`F(u,v^2)-u^5\leq15u^3v^2`$ gives $`a=O(v^2/t)`$ and $`t\asymp u`$. Set $`w=v^2/t`$. Evaluating the left side at $`r=0`$ gives a negative number whose absolute value is between $`20a^2t^3`$ and $`O(a^2t^3+azt^2)`$. In the expansion the only positive term is $`5a^3t^2`$, dominated by the term $`-25a^2t^3`$. Since $`F(U,Z)`$ increases in $`Z\geq0`$, it follows that $`r\gt0`$. Along the segment between $`z+at`$ and $`v^2`$, the derivative in $`Z`$ is between $`10u^3`$ and $`O(t^3)`$. Thus
```math
a=O(w),\qquad a^2\ll r\ll aw .
```

The collision equation is quadratic in $`z`$, with leading coefficient $`-10a`$ and linear coefficient $`-10(5at^2+(a^2-r)t+2a^3+ar)`$. Its discriminant divided by 100 is therefore the square of an integer $`W_1\geq0`$. Define
```math
T_1=5at^2-\frac{3r}{5}t+\frac{575a^4+16r^2}{250a}.
```
Expanding the discriminant gives
```math
62500a^2(W_1^2-T_1^2)=(547500a^5r+4800ar^3)t-J_0,
```
where $`J_0=130625a^8+80900a^4r^2+1600000a^4+256r^4`$. In this range $`T_1\gg at^2`$. The ratio of $`J_0`$ to the coefficient of $`t`$ is $`O(r/a)=O(w)=o(t)`$, using $`r\gg a^2`$. Thus $`W_1-T_1\gt0`$ for large $`t`$ in a short-interval sequence. The denominator of $`T_1`$ divides $`250a`$. Consequently
```math
1\leq k=250a(W_1-T_1)\ll
\frac{a^3r+r^3/a}{t}\ll\frac{a^2w^3}{t}.
```
Using $`a=O(w)`$ gives $`w^5\gg t`$ and hence $`v\gg u^{3/5}`$. In particular the estimates may be applied to a putative sequence with $`v/u^{3/5}`$ tending to zero, which lies in the required short-interval range.

## The second discriminant

Now fix $`a`$. Substitute $`W_1=T_1+k/(250a)`$ into the displayed identity. It gives the quadratic equation in $`t`$
```math
2500a^2kt^2-ar(4800r^2+547500a^4+300k)t
+J_0+2k(575a^4+16r^2)+k^2=0 .
```
Since $`t`$ is an integer, the discriminant divided by $`a^2`$ is an integer square $`W_2^2`$, with $`W_2\geq0`$. Put
```math
T_2=4800r^3+\gamma r,\qquad \gamma=547500a^4+\frac{100k}{3}.
```
Expansion yields
```math
T_2^2-W_2^2=\left(517000000 a^4 k+\frac{2080000}{9}k^2\right)r^2+J_2 ,
```
where $`J_2=10000k(130625a^8+1600000a^4+1150ka^4+k^2)`$. This is positive. The denominator of $`T_2`$ divides three. The bound $`T_2\gg r^3`$ and the identity above imply
```math
T_2-W_2\ll_a \frac{k+k^2}{r}+\frac{k+k^3}{r^3}.
```
For large $`r`$, this would be less than $`1/3`$ if $`k`$ were at most a sufficiently small constant times $`\sqrt r`$. It follows that $`k\gg_a \sqrt r`$. Also $`k\ll_a r^3/t`$ by the first discriminant, so $`r\gg_a t^{2/5}`$ and $`v\gg_a t^{7/10}`$ along any unbounded sequence of collisions with $`v=o(t)`$. Here $`r\to\infty`$ follows already from $`1\leq k\ll_a r^3/t`$.

To get finiteness at this scale, suppose $`v=O(t^{7/10})`$ with $`t`$ tending to infinity. Then $`r\asymp_a t^{2/5}`$ and $`k\asymp_a \sqrt r`$, with constants allowed to depend on the span bound. Thus $`T_2-W_2`$ is positive, bounded, and has denominator at most three. Pass to a subsequence on which it is a fixed value $`s\gt0`$. From $`2sT_2-s^2=T_2^2-W_2^2`$ we obtain
```math
9600sr-517000000a^4k-\frac{2080000}{9}k^2
=\frac{J_2-2s\gamma r+s^2}{r^2}=O_a(1/k).
```
The left side has denominator dividing nine and therefore vanishes for large $`k`$. This expresses $`r`$ exactly as a quadratic in $`k`$. The remaining equality $`2s\gamma r-s^2=J_2`$ then has unequal cubic coefficients: on the left the coefficient is $`(2080000/9)/144`$, and on the right it is $`10000`$. Hence it holds for only finitely many $`k`$, a contradiction. The identities for both discriminants were checked by symbolic expansion over the rationals.
