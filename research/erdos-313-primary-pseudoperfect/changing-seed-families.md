# Changing the polynomial seed after a balanced split

Call a two-prime polynomial extension balanced if both positive gaps $D,E$ have the same degree as the seed $R$ and $DE=R^2+1$. The successor product is $N=R(R+D)(R+E)$. The conditions refer to the prime candidates before specialization. We investigate whether switching families can keep such extensions going.

**No cycle.** A sequence of balanced extensions through polynomial seed families with positive leading coefficients cannot return to any earlier squarefree seed family, even up to an invertible affine change of parameter. This holds with differing seed degrees and without irreducibility assumptions on the candidates.

Indeed, at every step the change in the seed value is $R^2(2R+D+E)$, with the second factor strictly positive on the whole real line. In a cycle write $U$ for the composite parameter update, including the affine identification at the end. Then $R(U)-R$ is the sum of the nonnegative changes evaluated at their successive parameters. Its real zeros are exactly the real roots of the initial $R$: starting at such a zero keeps every subsequent seed value zero, and away from a zero the first change is strictly positive. At a root of $R$ the first summand has order two and all summands are nonnegative and vanish, so the sum has order two. Thus all real fixed points of $U$ have even multiplicity in $U-t$, using $R'\ne0$ there. If the cycle has $s$ steps, its update has degree $3^s$, since each successor product has three times the old seed degree and the ratios of consecutive seed degrees telescope. The polynomial $U-t$ has odd degree and cannot satisfy the fixed-point condition. [One-step real argument](repeating-polynomial-seeds.md)

**A quadratic seed cannot even reach a different quadratic polynomial family by a balanced split.** More precisely, if $R$ has degree two then $N$ cannot be $H(T)$ with $H$ quadratic and $T$ a polynomial, even over the reals. This obstruction persists after any nonconstant polynomial substitution for the input.

To see it, use a real affine parameter $x$ and $z>0$ so that $2zR=x^2-z^2+1$. Such a $z$ exists since $(1-z^2)/(2z)$ ranges over the whole real line and can match the minimum of $R$. Then

```math
 4z^2(R^2+1)=((x-z)^2+1)((x+z)^2+1).
```

These are distinct irreducible real quadratics. Hence, up to order, $2zD=h((x-z)^2+1)$ and $2zE=h^{-1}((x+z)^2+1)$ for some $h>0$. Set $b=z(h-1)/(h+1)$ and use the three monic linears $A=x-z$, $B=x+z$, $C=x-b$. Dividing $R,R+D,R+E$ by their respective leading coefficients in $x$ gives $AB+1,AC+1,BC+1$. Write their monic product as $F$. The following square completion is obtained by expansion:

```math
 F=G^2+J,\qquad G=ABC+(A+B+C)/2,\qquad
 J=1+AB+AC+BC-(A+B+C)^2/4.
```

Here $G$ is a monic cubic and $J$ is quadratic with leading coefficient $3/4$. If $F$ were a quadratic of a cubic, completing its outer square would give $F=V^2+c$ with $V$ another monic cubic. If $V\ne G$, the degree of $(V-G)(V+G)$ is at least three. If $V=G$, the remainder is nonconstant. Both contradict the formula. The product-of-three-pairs identity is also familiar in the theory of Diophantine triples. [Dujella, square-product identity](https://dujella.github.io/pdf/ja99.pdf)

If $F(W)$ belonged to a quadratic family after a nonconstant polynomial substitution $W$, then $(F-c)(W)$ would be a constant times a square for some $c$. A polynomial that becomes a square upon composition can have at most one root of odd multiplicity over the algebraic closure: two such roots would make $W-u$ and $W-v$ two squares up to scale differing by a nonzero constant. As $F-c$ has even degree, it would already be a square up to scale, which we just excluded. This reasoning applies over the complex numbers as well since the square-completion degree obstruction works there.

## Individual integer hits

Suppose the data are rational, and a fixed quadratic target has the form $H(s)=a s^2+b s+c$, with $a>0$. If $4a$ times the leading coefficient of $N$ in the original parameter is a rational square, there are only finitely many pairs of integers $t,s$ with $N(t)=H(s)$. The parameter $s$ can be chosen separately at each integer input.

Indeed $(2as+b)^2=4aN(t)+b^2-4ac$. Coefficient matching gives a rational cubic $V$ whose square agrees with the right side in degrees six through three. The remainder has degree exactly two by the square-completion identity, scaled and translated back to $t$. For an unbounded sequence of integer hits one of $2as+b$ and $-(2as+b)$ would differ from $V(t)$ by $O(1/|t|)$, by dividing the quadratic remainder by the sum of the two same-sign quantities of cubic size. That difference lies in a fixed rational lattice, so would be zero for all large hits. The nonzero quadratic remainder has at most two roots.

For any leading square class, one also gets finiteness except possibly for two values of the minimum $c-b^2/(4a)$ of the target. For a rational value $v$ of that minimum, remove the square polynomial factor of $N(t)-v$ and write the remaining squarefree factor as $L_v$. If $\deg L_v\ge3$, the curve $y^2=4aL_v(t)$ (absorbing any constant into $L_v$) has positive genus. Apart from the finitely many zeros of the removed square factor, integer hits give $S$-integral points for a fixed finite set of primes: $t$ is integral, $y$ is rational, and its square has a bounded denominator because $L_v$ is a fixed rational polynomial. Siegel's theorem on integral points gives finiteness. Degree zero is impossible by the polynomial obstruction above. Degree two requires the square factor removed from the sextic to have a square root of degree two. Each such fiber uses at least two zeros of $N'$ counted with multiplicity, since a root of multiplicity $e$ uses $e-1\ge\lfloor e/2\rfloor$ of them. Distinct fibers use disjoint zeros and $\deg N'=5$, giving at most two exceptional values. This last assertion is a finiteness result, without an effective enumeration. [Levin, Theorem 1.1 and hyperelliptic model (1.1)](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.818/)

**Equal leading coefficients of the gaps.** In this case $h=1$. For any rational quadratic target, there are only finitely many integer hits at which the seed is integral and both new candidates are primes. This includes every leading square class and minimum.

Indeed, in the normalized coordinate the two candidates are $(x^2+1)/z-x$ and $(x^2+1)/z+x$, while $2R=(x^2+1)/z-z$. Thus $z-x$ and $z+x$ are integers at any integral specialization of all three, and $2z$ is a positive integer. The scaling from $F$ back to $N$ is now rational since $N=F/(2z^3)$. Write $F=P(x^2)$, where

```math
P(y)=(y-z^2+1)(y^2+(2-z^2)y+1).
```

Here $P'(0)=z^4-3z^2+3>0$. A fiber whose squarefree part has degree two must therefore contain a repeated root away from $x=0$, since $x=0$ has multiplicity at most two. Its normalized value must be a critical value of $P$. One quarter of the discriminant of $P'$ is $z^2(z^2-3)$. For positive half-integral $z$, this is nonzero. If its square root is irrational, the two critical values are distinct conjugates and neither is rational. Distinctness follows since a cubic fiber cannot have two distinct double roots. This excludes all rational exceptional minima.

If the square root is rational, $L=2z$ and $M=2\sqrt{z^2-3}$ are nonnegative integers, because a rational number with integral square is integral. Now $(L-M)(L+M)=12$, whose only pair of positive factors of equal parity is $2,6$. Thus $z=2$. The candidate primes are $(x-1)^2/2$ and $(x+1)^2/2$. Integrality gives integral $x$, and each integral candidate equals twice an integer square. Such candidates can only be prime at bounded inputs. This proves the assertion.

The original problem permits transitions outside these families and prime sets obtained without any nested family. These obstructions leave its full infinitude question open. [Full question and original sources](README.md)
