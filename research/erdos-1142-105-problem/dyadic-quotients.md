# Proper factors from a difference of squares

**Theorem.** Suppose $n>105$ is an integer of the form

```math
n=\frac{2^h+\sigma}{2^t+\tau},\qquad
h,t\ge1,\qquad \sigma,\tau\in\{-1,1\}.
```

Then some positive $k$ with $2^k<n$ gives a nonprime difference. All exponents and both signs are unrestricted. The argument is unconditional.

More generally, let $dn+b^2=A^2$ with positive integers $d,A$ and an integer $b$. If $b^2+d2^k=V^2$ for an integer $k\ge1$ and a nonnegative integer $V$, and $A>V+d$, then $n-2^k$ is composite. Indeed

```math
d(n-2^k)=(A-V)(A+V).
```

Both positive integer factors exceed $d$, so their product divided by $d$ is larger than either. If this integer were prime, it would divide one of the two smaller factors, an impossibility. The factors can also be recovered explicitly: with $g=\gcd(d,A-V)$, the two integer factors of $n-2^k$ are $(A-V)/g$ and $(A+V)/(d/g)$, each greater than 1.

## Applying the criterion

Any candidate $n>105$ must be divisible by 15. Otherwise one of $p=3,5$ does not divide $n$, and some $1\le k\le p-1$ gives $2^k\equiv n\pmod p$ because 2 generates both unit groups. The difference exceeds $p$. No power of 2 is $-1$ modulo 15: being $-1$ modulo 3 requires an odd exponent, and being $-1$ modulo 5 requires an exponent congruent to 2 modulo 4. This excludes **every** divisor $n>105$ of $2^h+1$, with arbitrary cofactor.

It remains to take $dn=2^h-1$, with $X=2^t$ and $d=X+\tau$. Since $3\mid n$, $h$ is even. Put $A=2^{h/2}$ and use the identity

```math
1+4X(X+\tau)=(2X+\tau)^2 .
```

Thus $k=t+2$ works whenever $A>3X+2\tau$. In particular it works for $h\ge3t$ and $n>105$. To see this, if $A\le3X+2$, then $X^{3/2}\le3X+2$, forcing the power of two $X$ to lie in $`\{2,4,8\}`$. In those cases $n\le ((3X+2)^2-1)/(X-1)\le97$, a contradiction.

For $h<3t$, if $d=X-1$ then $t\mid h$. For $t\ge2$ this follows from the exact order $t$ of 2 modulo $2^t-1$, since all earlier positive $2^j-1$ are smaller than the modulus. For $t=1$ the divisibility is automatic. Thus $h=t$ or $2t$, giving $n=1$ or $n=X+1$. The latter has the allowed difference 1.

If $d=X+1$, the order of 2 modulo $d$ is $2t$. No earlier positive exponent works: for $j<t$ use size, and for $t\le j<2t$ use $2^j\equiv-2^{j-t}\pmod d$ and $2^{j-t}+1<d$. Hence $h=2t$ and $n=X-1$. Divisibility by 3 forces $t$ even. Now $n-8=(2^{t/2}-3)(2^{t/2}+3)$, and both factors exceed 1 at $n>105$.

The theorem includes arbitrarily long base-$`2^t`$ repunits, for which the number of nonzero binary digits is unbounded. For a general divisor of $2^h-1$ the square criterion still requires a cofactor $d$ and an allowed exponent with $1+d2^k$ square. An arbitrary candidate has no known representation meeting those conditions.
