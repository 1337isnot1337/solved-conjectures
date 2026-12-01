# Rigidity of polynomial extensions of an entire solution

Let $t$ stand for the product of a primary pseudoperfect prime set. Appending distinct new primes $Q_i(t)$ preserves the equation exactly when

```math
 B-t\sum_i B/Q_i=1,\qquad B=\prod_i Q_i .
```

Consider a fixed finite list of nonconstant polynomials in $\mathbb Z[t]$ with positive leading coefficients satisfying this identity. Equality at infinitely many distinct seeds already implies the identity. We classify the first two factors that such a formula must contain, and its final two factors whenever it has followed the usual recursion up to that point. The restriction to integral coefficients matters.

Write $f(t)=t(t+1)$. The standard list of length $k$ consists of $1+f^{\circ j}(t)$ for $0\le j<k$, with $f^{\circ0}(t)=t$. Each step uses $1/T=1/(T+1)+1/[T(T+1)]$. This is the Sylvester recursion in the variable starting product. [Brenton–Bruner on recursive unit-fraction solutions](https://doi.org/10.1017/S1446788700037745)

**Proposition.** Every nonempty list contains $t+1$. Every list with at least two factors also contains $t^2+t+1$. For lengths at most four, the standard list is the only possibility up to order. At arbitrary length, two final factors after any standard prefix must also be the two standard factors.

## The forced linear and quadratic factors

No two factors can have a common complex zero by the polynomial identity. On $[0,\infty)$ all factors are positive. Otherwise, at the largest real zero in this interval all other factors would be positive and the left side nonpositive. In particular $B(0)=1$ gives $Q_i(0)=1$ individually by integrality. At a negative real zero of a factor the product of the others is $-1/t>0$. Moving left from zero, a second negative factor cannot appear while one is already negative, since the product of the others at that transition would be negative. This also excludes a zero of another factor while the first is negative. Thus at most one factor has odd degree. Since $t\sum_i 1/Q_i$ tends to one at positive infinity, exactly one factor is linear with slope one. Its constant term forces it to be $t+1$. [Related sign argument for terminal-prime replacements](rational-replacements.md)

Remove $t+1$ and put $T=t(t+1)$. The same identity holds for the remaining product with coefficient $T$ in place of $t$. All remaining factors have even degree. They are positive on $(-\infty,-1]$ by looking at the leftmost possible zero there, using $T\ge0$ and positive signs at negative infinity. Their product at $-1$ is one, so each factor equals one at both $-1$ and $0$. Every quadratic factor has the form $1+aT$ for a positive integer $a$. Distinct quadratics have distinct $a$. The limit of $T\sum 1/Q_i$ is one, hence the sum of $1/a$ over all quadratic factors is one.

At most one of these integers can be at least four. Indeed, at $t=-1/2$, a factor with $a>4$ is negative, and one with $a=4$ is zero. Two negative factors, or a zero with a negative factor, are impossible by the same sign argument on $(-1,0)$ with $T<0$. If there is no $a=1$, the reciprocal sum therefore forces precisely $a=2,3,6$. To exclude this, let $B_0=(1+2T)(1+3T)(1+6T)$ and put

```math
 C=B_0-T\sum_{a\in\{2,3,6\}} B_0/(1+aT)=1+8T+14T^2 .
```

At $t=-1/2$ we have $C=-1/8$ and $TB_0=1/64$. All additional factors are strictly positive there because $1+6T$ is negative. With $V$ their product, the full identity is $CV-TB_0\sum V/Q_i=1$, where this sum is only over additional factors. Its left side is strictly negative, including when there are no additional factors. This contradiction forces $a=1$ and gives $1+T$.

## A two-factor finish at any depth

For every $j\ge0$ the polynomial $H_j(t)=f^{\circ j}(t)^2+1$ is irreducible over $\mathbb Q$. Here is a direct proof. Start at $H_0=t^2+1$. If $H_j$ is irreducible of even degree $d$ with root $\alpha$, then

```math
 N_{\mathbb Q(\alpha)/\mathbb Q}(1+4\alpha)=4^d H_j(-1/4).
```

All iterates $f^{\circ j}(-1/4)=-u/v$ in lowest terms have $v$ a power of two at least four, $u$ odd, and $0<u\le v/4$. These properties persist since $u/v$ goes to $u(v-u)/v^2$. The integer $u^2+v^2$ cannot be a square. Otherwise, writing it as $h^2$, the even numbers $h-u$ and $h+u$ have gcd two (since $h$ and $u$ are odd and coprime) and product $v^2$. They must be $2$ and $v^2/2$, giving $u=v^2/4-1>v/4$. Thus $H_j(-1/4)$ is a rational nonsquare. The displayed norm is also a nonsquare, so $1+4\alpha$ cannot be a square in $\mathbb Q(\alpha)$. Consequently $f(t)-\alpha$ is irreducible there. Any root $\beta$ of this quadratic has degree $2d$ over $\mathbb Q$ since $\alpha=f(\beta)$. This proves irreducibility of $H_{j+1}=H_j\circ f$.

After $j$ standard steps, the coefficient is $T=f^{\circ j}(t)$. If precisely two factors $Q,R$ remain, the exact identity factors as

```math
 (Q-T)(R-T)=T^2+1 .
```

Both differences are positive at sufficiently large positive inputs since the reciprocal identity gives $1/Q,1/R<1/T$. The right side is monic and irreducible, so one difference is the constant one and the other is $T^2+1$. This proves the final assertion. For a single remaining factor the identity immediately gives $T+1$. Together with the first two forced steps this covers lengths one through four.

For example, the genuine solution $t=1806$ has $t+1=1807=13\cdot139$. No extension of it can use a fixed integral-polynomial identity of the specified kind with all new values prime. This deduction allows arbitrary fixed length but does not exclude choosing factors specially for $1806$, using rational polynomial coefficients, or starting with prime supports unrelated by divisibility. Infinitude of the original set remains open. [Problem 313 and sources](README.md)
