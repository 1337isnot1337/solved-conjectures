# Prime divisors of cancelled Dickson collision gaps

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202) · [Squareclass finiteness](dickson-squareclasses.md)

Use the recurrence from the squareclass note and set $`F=D_\ell`$, with $`\ell\geq7`$ a prime congruent to 3 modulo 4. Its nonnegative coefficients and positive leading term give strict increase and strict convexity on nonnegative inputs. Therefore a nontrivial collision has four ordered inputs $`x,x+g,y,y+h`$ with $`x+g\lt y`$ and

```math
F(x+g)-F(x)=F(y+h)-F(y),\qquad g\gt h\gt0.
```

Set $`Q=\gcd(g,h)`$. Every prime divisor of $`gh/Q^2`$ is $`1`$ or $`-1`$ modulo $`\ell`$. If such a prime $`p`$ does not divide $`Q`$, the interval whose gap is coprime to $`p`$ has both endpoint discriminants $`s^2+4`$ squares or zero modulo $`p`$ for $`p\equiv1\bmod\ell`$, and nonsquares or zero for $`p\equiv-1\bmod\ell`$. If $`p\mid Q`$, the interval with the smaller $`p`$-adic gap valuation has both discriminants nonzero and of the specified character. In that case also $`p\equiv1\bmod4`$.

## Good primes and the prime degree

The Dickson identity is $`F(t-t^{-1})=t^\ell-t^{-\ell}`$. For $`s\in\mathbb F_p`$, take a root $`t`$ of $`T^2-sT-1=0`$ in $`\mathbb F_{p^2}`$. The two roots are $`t,-t^{-1}`$. For equal $`F`$ values, the $`\ell`$-th powers of the chosen roots are equal after swapping one choice if necessary. When $`\ell\nmid p^2-1`$, exponentiation by $`\ell`$ is injective on $`\mathbb F_{p^2}^\times`$, giving a permutation of $`\mathbb F_p`$. This is the relevant direction of Nöbauer's permutation criterion. [Henk and Xiang, Theorem 1.1](https://doi.org/10.1016/j.ffa.2004.06.005).

Differentiate over characteristic zero before reducing:

```math
F'(t-t^{-1})=\ell t^{1-\ell}\frac{t^{2\ell}+1}{t^2+1}.
```

The quotient here is a polynomial in $`t`$, with value $`\ell`$ when $`t^2=-1`$. For $`p\ne\ell`$ and $`\ell\nmid p^2-1`$, the derivative is nonzero at every residue. Away from $`t^2=-1`$, a zero would give $`(-t^2)^\ell=1`$ with $`-t^2\ne1`$, contradicting injectivity of exponentiation. Thus for $`a\ne b`$ the permutation property handles $`p\nmid a-b`$, and Taylor expansion with unit derivative handles $`p\mid a-b`$. Together,

```math
v_p(F(a)-F(b))=v_p(a-b)\qquad\bigl(p\ne\ell,\ \ell\nmid p^2-1\bigr).
```

At $`p=\ell`$, the Dickson identity and the $`\ell`$-th power map give $`F(X)\equiv X^\ell\bmod\ell`$. Reducing the derivative divided by $`\ell`$ gives

```math
\frac{F'(s)}{\ell}\equiv (t+t^{-1})^{\ell-1}
=(s^2+4)^{(\ell-1)/2}\pmod\ell.
```

Here $`s^2+4\ne0\bmod\ell`$ by the restriction on $`\ell`$. If $`k=v_\ell(a-b)\geq1`$, the linear Taylor term at $`b`$ has valuation $`k+1`$. For degrees $`2`$ through $`\ell-1`$, Taylor coefficients at an integer are multiples of $`\ell`$, since all nonleading coefficients of $`F`$ are multiples of $`\ell`$ and the relevant binomial coefficients $`\binom{\ell}{j}`$ are as well. The degree-$`\ell`$ term has valuation $`\ell k\geq k+2`$. For $`k=0`$, reduction modulo $`\ell`$ gives a nonzero value difference. Thus

```math
v_\ell(F(a)-F(b))=0\text{ if }v_\ell(a-b)=0,\qquad
v_\ell(F(a)-F(b))=v_\ell(a-b)+1\text{ otherwise}.
```

Equality of the two output gaps now forces equal input-gap valuations at every prime outside the two stated congruence classes.

## Discriminants at the other primes

Let $`p\equiv\pm1\bmod\ell`$ survive cancellation of the input gaps. Then $`p`$ is odd. First suppose $`p\nmid Q`$. Equality of output gaps gives two distinct residues $`s_1,s_2`$ in the interval with gap coprime to $`p`$ and $`F(s_1)=F(s_2)`$ in $`\mathbb F_p`$. Choose their roots $`t,u`$ as above with $`u^\ell=t^\ell`$. Thus $`u=\zeta t`$ for a nontrivial $`\ell`$-th root $`\zeta`$. A root outside $`\mathbb F_p`$ has norm $`-1`$ and is conjugate to $`-t^{-1}`$.

- If $`p\equiv1\bmod\ell`$, then $`\zeta\in\mathbb F_p`$. If the roots were outside $`\mathbb F_p`$, taking norms would require $`\zeta^2=1`$. Thus both roots are in $`\mathbb F_p`$ and both discriminants are squares or zero.
- If $`p\equiv-1\bmod\ell`$, then $`\zeta^p=\zeta^{-1}`$ and $`\zeta\notin\mathbb F_p`$. If one root lies in $`\mathbb F_p`$, the other lies outside. Taking norms then requires the square of the split root to equal $`-1`$, forcing its discriminant to be zero. Thus each discriminant is a nonsquare or zero.

If $`p\mid Q`$, let $`s`$ be an endpoint of the interval whose gap has smaller $`p`$-adic valuation $`k\geq1`$. Its output gap is divisible by $`p^{k+1}`$ because the other gap is. Taylor expansion forces $`F'(s)=0\bmod p`$. The derivative formula gives $`t^2\ne-1`$ and $`t^{2\ell}=-1`$. Thus $`\zeta=-t^2`$ is a nontrivial $`\ell`$-th root. If $`t`$ is in $`\mathbb F_p`$, then $`\zeta`$ is too, so $`p\equiv1\bmod\ell`$. If $`t`$ is outside $`\mathbb F_p`$, its conjugate is $`-t^{-1}`$, so $`\zeta^p=\zeta^{-1}`$ and $`p\equiv-1\bmod\ell`$. The discriminant is nonzero in both cases, and both endpoints have the same residue. Also $`F(s)^2+4=(t^\ell+t^{-\ell})^2=0`$ in $`\mathbb F_p`$, giving $`p\equiv1\bmod4`$.

## Input progressions

Take $`M`$ a positive multiple of $`\ell`$ and use the polynomial $`F(MX)`$. The coefficient of $`X`$ in $`F`$ is $`\ell`$, by the derivative identity at $`t=1`$. After dividing $`F(Mb)-F(Ma)`$ by $`M(b-a)\ell`$, every remaining term after the constant 1 is a multiple of $`M^2`$. For degrees 3 through $`\ell-2`$ this follows from odd parity and the coefficients being divisible by $`\ell`$, while the leading term contributes the factor $`M^{\ell-1}/\ell`$. Thus for a collision in $`F(MX)`$, the cancelled gaps in the indices are congruent to each other modulo $`M^2`$. Also no prime dividing $`M`$ survives their cancellation, since the divided difference is a unit at each such prime. These conditions give lower bounds on normalized gaps while leaving arbitrarily large coprime candidates.

## Exact norm identity

Over the real $`\ell`$-th cyclotomic field write $`c=\zeta+\zeta^{-1}`$ for a primitive $`\ell`$-th root $`\zeta`$. The divided difference is

```math
\frac{F(a)-F(b)}{a-b}
=\mathop{\mathrm{Norm}}_{\mathbb Q(c)/\mathbb Q}
 \left((a-b)^2+(2-c)(ab+2+c)\right).
```

Indeed, substitute $`a=t-t^{-1}`$ with $`t`$ transcendental. For each nonzero $`j\bmod\ell`$ the root $`b=\zeta^j t-\zeta^{-j}t^{-1}`$ gives $`F(b)=F(a)`$. Pairing $`j`$ with $`-j`$, the corresponding monic quadratic in $`b`$ has coefficients given by their sum $`c_j a`$ and product $`a^2+4-c_j^2`$, where $`c_j=\zeta^j+\zeta^{-j}`$. These quadratics account for all roots of the divided difference. This writes the collision equation as equality of two positive norms times coprime widths. Several arguments above impose conditions on their prime divisors and their residues, while proving global absence of equality still requires control of these norms as the endpoints grow.

Exact checks for degrees 7, 11, 19, and 23 covered 89,016 valuation comparisons, 14,809 equal-value residue pairs, 180 norm identities, and 1,600 progression quotients.
