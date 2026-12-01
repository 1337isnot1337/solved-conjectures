# Cubic factors give new cofactor families at one third and two thirds of a period

There are $\gg D^{1/4}\log D$ distinct odd cofactors $d\le D$ which exclude all sufficiently large quotients $n=(2^h-1)/d$ by a cubic factor, although **no** centered trinomial at that same cofactor has any rational polynomial factor and no off-center trinomial at that cofactor has a linear or quadratic factor. These assertions hold unconditionally. The exclusion uses $k=2h/3+s$ with an explicit shift $s$ depending on the cofactor. The underlying cubic identity is due to Schinzel. [Schinzel, Theorem 8, family T5, and p. 13](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.zamlynska-aa3b2a30-9a73-456e-be32-024a741a26ec/c/rm32901.pdf#page=12)

## The sextic classification and its size

For the two sextics $X^6-TX^2-1$ and $X^6-TX^4-1$, $T=d2^s>0$, set aside the cofactors $d=1,2^w\pm1$. Then reducibility is equivalent to the existence of a dyadic rational $u$ satisfying, respectively,

```math
T=4(u-u^4)\quad\text{or}\quad T=4(u^4-u).
```

Indeed the cubic $Y^3-TY-1$ or $Y^3+TY-1$ is irreducible, since a rational root would force one of the dyadic binomial cofactors by the [rational-root argument](off-center-quadratics.md). The substitution $Y=1/X^2$ and reversal give the second sextic from the plus sign. Consider the substitution $Y=X^2$ in either cubic, and let $\theta$ be a root of the cubic. The tower from $\mathbb Q$ through $\mathbb Q(\theta)$ to $\mathbb Q(\sqrt\theta)$ has total degree 3 or 6. In the reducible case neither square root has degree 6, and their two conjugacy classes have size 3. They are distinct because a degree-three conjugacy class stable under negation would contain zero. Thus the sextic splits as two monic cubics of the form

```math
(X^3+aX^2+bX+c)(X^3-aX^2+bX-c).
```

All coefficients are dyadic because the roots are integral over $\mathbb Z[1/2]$. Comparing the constant and fourth-degree coefficients gives $c^2=1$, $2b=a^2$. The coefficient of $X^2$ is $b^2-2ac=4(u^4-u)$ with $u=ac/2$. Conversely these equations give the splitting for every dyadic $u$. In particular the reciprocal factorization is

```math
X^6-4(u^4-u)X^4-1=(X^3+2uX+2u^2X^2+1)(X^3+2uX-2u^2X^2-1).
```

The number of distinct odd parts $d\le D$ of nonzero $4(u^4-u)$, using absolute values, is $O(D^{1/4}\log(2D))$. Write $|u|=2^w a$ with $a$ positive odd. If $w\ge1$, then $d=a|2^{3w}a^3\pm1|\gg 2^{3w}a^4$, giving $O(D^{1/4})$ possibilities by a geometric sum. For $w=0$, the isolated input $a=1$ contributes at most one cofactor. For $a\ge3$, write $a\pm1=2^b c$ with $c$ odd. Factoring $a^3\pm1$ gives $d=ac(a^2\mp a+1)\gg2^{3b}c^4$, with the same count.

If $w=-v<0$, write $L=2^v$. Then $d=a|a^3\pm L^3|$. For the plus sign, or for $a/L$ outside $[1/2,2]$, this is $\gg a\max(a,L)^3$. Thus $a\ll D^{1/4}$ and there are $O(\log(2D))$ choices of $v$. In the remaining cancellation range $a\asymp L$, we have $d\gg L^3|a-L|$ and $a\ne L$. For each dyadic $L$ the number of possible $a$ is $O(\min(L,D/L^3))$, since the nonzero integer distance is bounded above by a constant times $D/L^3$. Summing over $L$ below and above $D^{1/4}$ gives $O(D^{1/4})$. The lower bound below shows the order of this upper estimate is attained even under the extra exclusions.

## Cofactors missed by all the preceding quadratic and centered factors

Choose odd $a$ with $v_3(a)=1$ in the interval $[D^{1/4}/4,D^{1/4}/2]$, and integers $1\le v\le(2/3)\log_2 a$. Take $u=-a/2^v$, so

```math
d=a(a^3+2^{3v}),\qquad T=4(u^4-u)=d2^{2-4v}.
```

Since $2^{3v}\le a^2$, each $d$ lies strictly between $a^4$ and $(a+1)^4$ and below $D$ for large $D$. Within each such interval the $d$ strictly increase with $v$. The allowed odd integers with $v_3(a)=1$ occupy two residue classes modulo 18. Thus there are $\gg D^{1/4}\log D$ distinct cofactors, all with $v_3(d)=1$.

A centered factor from $L_3(c)=c(c^2+3)$ cannot have odd part with 3-adic valuation one. For dyadic $c$ with $3\nmid c$ neither factor vanishes modulo 3, and otherwise the valuation is $v_3(c)+1\ge2$. For odd primes $\ell\ge5$ the [centered count](moving-exponent.md) gives only $O(D^{1/5}(\log(2D))^2)$ cofactors for **all** such $\ell$ together. To include positive odd integral $c$ explicitly, $L_\ell(c)$ is odd for these primes, so $c\le D^{1/\ell}$ and $\ell\ll\log(2D)$. This count is of lower order than $D^{1/4}\log D$. Removing these, the $O(\log(2D))$ binomial cofactors and 11 still leaves the claimed order of magnitude. The [off-center theorem](off-center-quadratics.md) excludes every linear or quadratic factor for each remaining cofactor.

For every cofactor in the construction, take an integer quotient $n=(2^h-1)/d$ with $n>2^{12}+13$ and $h\ge6\log_2(8d)$. If $13\nmid n$, the fact that 2 generates the units modulo 13 gives a proper divisor 13 of some $n-2^k$ with $1\le k\le12$. Otherwise $13\mid2^h-1$, hence $12\mid h$. Put $X=2^{h/6}$ and $k=2h/3+2-4v$. We have $2^v\le a^{2/3}\le d^{1/6}$, $|u|\le d^{1/4}$ and $X\ge8d$. Hence $k>0$, and both displayed cubic factors are integers. In each factor the absolute value of the terms below degree three is at most $2\sqrt d X^2+2d^{1/4}X+1<X^3/2$, so both factors exceed $d$. Their product is $d(n-2^k)$, making the difference positive and $k$ allowed. If the difference were prime, it would divide one factor and the other would divide $d$, which is impossible. This proves the exclusion for every sufficiently large quotient of each selected cofactor.

For example, take $a=3,v=1$, giving $d=105$. Here $12\mid h$ for every integer quotient, since $3,5,7$ divide 105 and their orders have least common multiple 12. The first such quotient above 105 is at $h=24$. For all $h\ge24$ in this progression $X\ge16$, $k=2h/3-2$, and both cubic factors exceed 105 (the smaller is $X^3-9X^2/2-3X-1$). Thus all quotients at this cofactor are covered, including the finite initial range.

These results separate algebraic tests at the same cofactor. An individual integer can have different cofactors through different multiples of its binary period. The argument does not force an arbitrary candidate to have a cofactor in the constructed family.
