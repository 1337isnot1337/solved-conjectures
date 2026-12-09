# Erdős #324: exact local displacement tests for fifth powers in a unit progression

Erdős dot 1. Partial result. This gives necessary and sufficient integral $`p`$-adic criteria for the fourth variable with *fixed displacement*, including the unit balls relevant to restricting a quintic to an arithmetic progression. Local existence does not establish a positive integer collision.

## Statements

Let $`r`$ be a nonzero integer. We seek $`a,b,c,d\in\mathbb Z_p`$ with
```math
 a^5+d^5=b^5+c^5,\qquad b+c-a-d=r .
```
With no ball prescribed, these equations have local solutions at every prime if and only if $`30\mid r`$. For a specified unit ball $`s+p^j\mathbb Z_p`$, $`s\in\mathbb Z_p^\times,\ j\ge1`$, requiring all four inputs to lie in this ball gives the following sharper exact test:

| Prime and ball | Condition on $`v_p(r)`$ |
|---|---|
| Odd $`p`$, any $`j\ge1`$ | $`v_p(r)\ge2j`$ |
| $`p=2,\ j\ge2`$ | $`v_2(r)\ge2j+2`$ |
| $`p=2,\ j=1`$ (all four odd) | $`v_2(r)=4`$ or $`v_2(r)\ge6`$ |

In particular **an all-odd integral fifth-power collision cannot have displacement of valuation 5**. The obstruction is exact locally, rather than a bounded modular guess.

## Proof of the unit-ball tests

Put $`a=s,\ x=b-a,\ y=c-a,\ d=s+x+y-r`$ for constructions, and allow $`s`$ to be any point of the ball for necessity. The equation says
```math
 C_s(x,y):=(s+x+y)^5-(s+x)^5-(s+y)^5+s^5
 =(s+x+y)^5-(s+x+y-r)^5.
```
Here $`x,y,r\in p^j\mathbb Z_p`$. The right side has valuation $`v_p(r)+v_p(5)`$ at odd primes and $`v_2(r)`$ at 2, by the elementary unit difference formula for fifth powers (or LTE). On the left every mixed coefficient is divisible by 5 and each monomial contains $`xy`$. This gives the necessary bound $`v_p(r)\ge 2j`$ at odd primes.

For sufficiency at odd primes, take $`\delta=p^j,\ y=\delta,\ x=\delta B`$. Subtract the right side from the left and divide by $`5\delta^2`$. This is an integral polynomial in $`B`$, reducing modulo $`p`$ to
```math
                       4s^3 B-s^4 r/\delta^2.
```
Indeed the other mixed terms contain an additional $`\delta`$, and among the shifted terms only the linear term in $`r`$ survives. The slope is a unit, so Hensel gives a solution for every stipulated $`r`$.

At 2, put $`A=x/2,B=y/2,m=s+A+B`$, all integral. Expansion about $`m`$ gives the exact factorization
```math
                       C_s(x,y)=80mAB(m^2+A^2+B^2).
```
For $`j\ge2`$, $`A,B`$ are even and the two factors involving $`m`$ are odd. Therefore a nonzero $`C_s`$ has valuation $`2+v_2(x)+v_2(y)`$. For $`j=1`$, if $`A,B`$ are both odd, then $`m`$ is odd and the valuation is 4. If both are even, it is at least 6. If exactly one is odd, then $`m`$ is even, the bracket is odd, and the valuation is again at least 6. The right side is nonzero, so these three cases prove necessity.

For $`2,j\ge2`$, take $`y=\delta=2^j,\ x=\delta B`$. Subtract the right side and divide by $`20\delta^2`$. This is integral because the cubic mixed coefficients are multiples of 30 and have an extra $`\delta`$, and the degree-four and degree-five mixed terms have at least two extra factors of $`\delta`$. The terms of order at least 2 in $`r`$ are even after dividing, since $`4\delta^2\mid r`$. Modulo 2 the result is $`s^3B-s^4 r/(4\delta^2)`$, with unit slope, proving sufficiency. This also supplies every valuation $`\ge6`$ in the odd ball by working in any smaller ball modulo 4.

For $`2,j=1`$ and $`v_2(r)=4`$, use $`x=y=2`$, $`s=m-2`$ and treat $`m`$ as variable. Divide the equation by 16. The resulting integral polynomial is
```math
5m(m^2+2)-\frac{(m+2)^5-(m+2-r)^5}{16}.
```
Modulo 2 this is $`m^3-(r/16)m^4`$, which vanishes at $`m=1`$ with derivative 1. Hensel applies. To get distinct $`b,c`$, replace $`y`$ by $`2+32`$, keeping $`x=2`$: after division by 16 the polynomial and its derivative modulo 2 are unchanged. In the other Hensel constructions one may also vary $`y`$ freely in $`\delta(1+p\mathbb Z_p)`$ and choose it to avoid the finitely many $`y`$ that give $`x=y`$ or $`d=a`$: substituting either equality gives a nonzero polynomial in $`y`$, as is seen at $`y=0`$. The other equalities are already excluded by $`r\ne0`$, $`\mathop{\mathrm{val}}(y)<\mathop{\mathrm{val}}(r)`$, and injectivity of the fifth power on the unit ball.

## Unrestricted solutions

For $`p=2,3,5`$, $`z^5\equiv z\pmod p`$ forces $`p\mid r`$. For $`p=2,3`$ satisfying this condition set $`a=0,c=1,d=b+1-r`$. The polynomial $`b^5+1-(b+1-r)^5`$ vanishes at $`b=0`$ modulo $`p`$, with unit derivative there. At $`p=5`$, after dividing the polynomial by 5 its coefficients are integral, its constant term vanishes modulo 5 when $`5\mid r`$, and its derivative at 0 is a unit. Hensel again applies.

For $`p\ge7,\ p\mid r`$, the same $`a=0,c=1`$ construction works (without division by 5). For $`p\ge7,\ p\nmid r,\ p\not\equiv1\pmod5`$, choose $`a=0,b=c=1`$ and $`d^5=2`$ modulo $`p`$, using bijectivity of fifth power. Then $`b+c-a-d\ne0`$, since $`d=2`$ would imply $`p\mid30`$. For $`p\equiv1\pmod5`$, choose $`a=d=0,b=1,c=-\zeta`$ with a nontrivial fifth root of unity modulo $`p`$; again the displacement is nonzero. In either case scale the tuple modulo $`p`$ to the prescribed displacement. The two equations have a rank-two Jacobian modulo $`p`$: the power row is zero at $`a=0`$ and nonzero at $`b\ne0`$, whereas the displacement row is nonzero at $`a`$. This gives a lift. These unrestricted constructions are statements about local points, not about ordering.

## Check and consequence

The centered identity and absence of valuation 5 were checked independently on all 17,500 triples of odd $`s`$ from $`-27`$ to 27 and even $`x,y`$ from $`-24`$ to 24. For a global candidate $`f(n)=(Mn+s)^5`$, $`\gcd(M,s)=1`$, any collision in the inputs to the fifth power has displacement divisible by the square of the odd part of $`M`$; the stronger tests in the table apply at 2. Conversely every nonzero displacement obeying those tests and $`30\mid r`$ passes the integral local tests at all primes. Thus shrinking to such a progression cannot by itself supply a fixed-displacement local contradiction on the still-admissible displacement classes.
