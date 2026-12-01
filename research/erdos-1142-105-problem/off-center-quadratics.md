# All off-center linear and quadratic polynomial factors

Let $r>j>0$, $r\ne2j$, let $T=d2^s>0$ with $d$ odd and $s$ an integer, and put $f(X)=X^r-TX^j-1$. If $f$ has a rational factor of degree one or two, then either $d=1$, $d=2^v\pm1$ for some positive integer $v$, or $d=11$. In the last case dividing both exponents by their gcd gives $(r_0,j_0)=(5,1)$ and $T=11/4$. This is a necessary condition for arbitrary exponents. The exceptional reduced polynomial actually has a quadratic factor.

For the 105 problem put $dn=2^h-1$, take $r\mid h$ and set $X=2^{h/r}$, $k=jh/r+s$. Then $f(X)=d(n-2^k)$. Every cofactor on the list already gives a witness for each integer quotient $n>105$. The [dyadic quotient theorem](dyadic-quotients.md) treats $1,2^v\pm1$. For $d=11$ we have $10\mid h$, and $n>105$ implies $h\ge20$. With $X=2^{h/5}$ and $k=h/5-2$,

```math
44(n-2^k)=(2X^2-2X-1)(2X^3+2X^2+3X+4).
```

Both factors exceed 44 for $X\ge16$, and $k$ is allowed. If $n-2^k$ were prime, one of those factors would have to divide 44. This exhausts the cofactors reachable by linear and quadratic factors away from the center. Higher-degree factors remain possible.

## Conjugate roots and defective Lehmer pairs

Write $R=\mathbb Z[1/2]$. Every root and its inverse are integral over $R$ by the monic polynomial and its signed reciprocal. A rational root must be a unit of $R$, hence a signed power of two. Substitution into $T=(X^r-1)/X^j$ gives one of the stated dyadic binomial cofactors. For a quadratic root $\alpha$, pass to $\alpha^{\gcd(r,j)}$. This gives either a rational root of the reduced polynomial or a conjugate quadratic pair for it. We can therefore assume $\gcd(j,m)=1$ where $m=r-j$, and $j\ne m$.

Let $\beta$ be the conjugate, $c=\alpha+\beta\in R$ and $W=\alpha\beta$ a unit of $R$. Subtract the two equations $T=\alpha^m-\alpha^{-j}=\beta^m-\beta^{-j}$ to obtain

```math
W^j(\alpha^m-\beta^m)=-(\alpha^j-\beta^j).
```

Write $z=\alpha/\beta$, $U=z+z^{-1}=c^2/W-2$. If $z$ is a root of unity, its rational trace is an integer in $[-2,2]$. Its possible orders for distinct roots are 2, 3, 4 and 6. If $z^m=1$ then also $z^j=1$, impossible by coprimality. Otherwise the absolute values of both roots equal $\sqrt{|W|}$ and

```math
|W|^{r/2}=|z^j-1|/|z^m-1|\in[1/2,2].
```

Since $r\ge3$, this implies $|W|=1$. Now $\alpha^2=Wz$ is a root of unity, so $T=\alpha^m-\alpha^{-j}$ is a rational algebraic integer of absolute value at most two. This gives $d=1$.

Suppose henceforth that $z$ has infinite order. In particular $c\ne0$. Set $t=\min(2v_2(c),v_2(W))$ and $(A,B)=2^{-t/2}(\alpha,\beta)$. Then $P=(A+B)^2$ and $Q=AB$ are relatively prime nonzero integers, since $Q$ is a signed power of two and at least one of $P,Q$ is odd. Both $A,B$ are algebraic integers by the equation $Y^4-(P-2Q)Y^2+Q^2=0$. This is a Lehmer pair. Its integers $u_i$ are $(A^i-B^i)/(A-B)$ for odd $i$, and $(A^i-B^i)/(A^2-B^2)$ for even $i$.

Put $M=\max(j,m)$. An odd primitive divisor of $u_M$ divides neither $(A^2-B^2)^2=P(P-4Q)$ nor any earlier $u_i$. At any prime ideal over that divisor, both Lehmer denominators are units. The conjugate equation, whose scaling factors are units away from 2, forces the same ideal to divide $A^{\min(j,m)}-B^{\min(j,m)}$, a contradiction. The prime 2 cannot be primitive for $M>3$. If $P$ is even it divides $P(P-4Q)$. If both $P,Q$ are odd it divides $u_3=P-Q$. If $P$ is odd and $Q$ even, then at each prime ideal above 2 exactly one of $A,B$ is a unit, so their positive powers have nonzero difference modulo that ideal. Thus for $M>3$ the pair is $M$-defective. The primitive divisor theorem gives $M\le30$. [Bilu, Hanrot and Voutier, Theorem 1.4](https://doi.org/10.1515/crll.2001.017)

## Bounding the rational trace

Define $V_i(U)=z^i+z^{-i}$ and $F_i(U)=(V_i(U)-2)/(U-2)$. The recurrence $V_0=2$, $V_1=U$, $V_{i+1}=UV_i-V_{i-1}$ makes $F_i$ a monic integer polynomial of degree $i-1$, with $F_1=1$. One has

```math
F_i(z+z^{-1})=z^{1-i}(1+z+\cdots+z^{i-1})^2,
\qquad W^r=F_j(U)/F_m(U).
```

The second equality is the squared conjugate equation after cancelling the powers of $W$. The polynomials $F_j,F_m$ have no common zero over any field. Lift a proposed zero to $z+z^{-1}$ in its algebraic closure. For $z\ne1$ we would have $z^j=z^m=1$, while for $z=1$ the two values are $j^2,m^2$. Since $U\in R$ and $W$ is a unit of $R$, reducing modulo an odd prime proves that both values $F_j(U),F_m(U)$ are units of $R$.

For $\min(j,m)>1$ and integral $U$, their integer values are coprime, so one has absolute value 1. All complex roots of $F_i$ lie in $[-2,2]$ by the displayed identity. Thus $|U|\ge4$ is impossible. Removing the five root-of-unity traces leaves $U=\pm3$.

If $U=p/D$ in lowest terms with $D>1$, the unit condition and monicity give $|F_i(U)|=D^{1-i}$ for $i=j,m$. For any odd $i\ge3$, $F_i(U)>1$ for $|U|>2$. For $U>2$ this follows from the geometric sum of reciprocal powers of positive $z$ with $z>1$. For $U<-2$ put $z=-v$, $v>1$. The square root of $F_i(U)$ is $(v^{i/2}+v^{-i/2})/(v^{1/2}+v^{-1/2})>1$. If both indices exceed one, at least one is odd, so $-2<U<2$. Take $|z|=1$ and integers $a,b$ with $aj+bm=1$, $|a|\le m$ and $|b|\le j$. From $|z-1|\le|a||z^j-1|+|b||z^m-1|$ we get

```math
1\le m\sqrt{F_j(U)}+j\sqrt{F_m(U)},\qquad
D^{\min(j,m)-1}\le(j+m)^2 .
```

### When one index equals one

For $M=2$ the polynomial is cubic and a quadratic factor leaves a rational root. For $M=3$, the negative reciprocal substitution interchanges $j=1$ and $j=3$. A monic quadratic splitting of $X^4-TX-1$ has form $(X^2+aX+b)(X^2-aX+c_0)$, with $bc_0=-1$ and $a^2=b+c_0$. Both constants are dyadic units. After interchanging them, $b=2^v>0$. Since $T>0$, $a\ne0$ and $v>0$. The numerator $2^{2v}-1$ of $a^2$ lies strictly between consecutive squares, so this equation is impossible.

For even $M=2l\ge4$, one has $F_M(U)=(U+2)H_l(U)^2$, where $H_1=1$, $H_2=U$, $H_{l+1}=UH_l-H_{l-1}$. Indeed $H_l(2\cos\theta)=\sin(l\theta)/\sin\theta$. Both factors are units of $R$. If $U$ is an odd integer, $U+2=\pm1$. For even integral $U$ and odd $l\ge3$, the recurrence gives odd $H_l(U)$, hence $|H_l(U)|=1$. Its roots lie in $[-2,2]$, excluding $|U|\ge4$. For even integral $U$ and even $l$, $U$ divides $H_l(U)$, so $U,U+2$ are signed integer powers of two, implying $|U|\le4$.

For nonintegral $U=p/D$, one has $U+2=\pm1/D$ and $|H_l(U)|=D^{1-l}\le1$. Since $|H_l(U)|\ge l$ for $|U|\ge2$ by the same trigonometric identity or its hyperbolic counterpart, $U=-2+1/D$. Write $U=-2\cos\epsilon$. Then $\sin(\epsilon/2)=1/(2\sqrt D)$, so $\epsilon\le\pi/(2\sqrt D)$. If $D\ge l^2$, the bound $l\epsilon\le\pi/2$ gives $|H_l(U)|\ge 2l/\pi>1$. Thus $D<l^2\le225$.

For $M=5$, $F_5(U)=(U^2+U-1)^2$. At an integer $U$ the expression inside the square is odd, hence $\pm1$, giving $|U|\le3$. At a noninteger $U=p/D$ we have $|U|<2$ by the odd-index argument and $p^2+pD-D^2=\pm1$. If $D\ge8$, the odd square $(p+D/2)^2=5(D/2)^2\pm1$ forces the plus sign modulo 8. Put $x=|p+D/2|$. The coprime consecutive integers $(x-1)/2,(x+1)/2$ have product with odd part 5. The odd member must be 1 or 5. The former gives no solution, and with 5 the even neighbor must be 4 because 6 introduces the prime 3. Thus $x=9$, $D=8$ and in all cases $D\le8$.

For the remaining odd indices $7\le M\le30$, Voutier's Theorem 1(ii) and Table 2 classify defective Lehmer pairs up to multiplying both roots by a fourth root of unity. Written as $(\sqrt a\pm\sqrt b)/2$, the odd-index entries give $U=4a/(a-b)-2$. All lie strictly between $-2$ and 2 and have reduced denominator at most 9. The nonempty odd rows are 7, 9, 13 and 15. The later corrections concern other indices. [Voutier, Theorem 1 and Table 2](https://arxiv.org/pdf/1201.6659) · [Corrections and clarifications](https://arxiv.org/abs/2411.07909)

## Exact finite calculation

For each surviving $j,m,U$, recover $W$ from the signed dyadic units satisfying $W^r=F_j(U)/F_m(U)$, then $c$ from $c^2=W(U+2)$. Discard a square discriminant. The coefficient of $X$ in $X^j$ modulo $X^2-cX+W$ is nonzero, since otherwise $z^j=1$. Comparing both remainder coefficients of $X^r-1$ and $TX^j$ recovers and tests $T$ exactly. For an endpoint the bounds above allow the common overestimate $|U|\le4$ for integers and $|U|<2$, $D\le256$ otherwise. In the interior use the tighter denominator bound already proved.

The [standalone rational-arithmetic calculation](check_quadratic_factors.py) tests 89,616 ordered triples and returns exactly $r=5$, $j=1$, $T=11/4$, $c=1$, $W=-1/2$. The explicit factorization above verifies the surviving entry directly. Schinzel's Lemma 53 previously excluded linear and quadratic factors for coprime exponents and integer middle coefficients of absolute value greater than two, for either sign of the constant. The dyadic denominator in the surviving quintic is essential. Bremner and Ulas study rational coefficient families by prescribed degree and factorization type. [Schinzel, Lemma 53, pp. 65–66](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.zamlynska-aa3b2a30-9a73-456e-be32-024a741a26ec/c/rm32901.pdf#page=65) · [Bremner and Ulas](https://arxiv.org/abs/1112.4267)
