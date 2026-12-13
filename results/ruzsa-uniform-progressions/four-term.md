# Four-term construction with a smaller constant

For the ordinary four-term progression one can replace the large bin code in [the proof](proof.md) by just three digits in base 13. This gives the explicit bound

```math
\rho_4(\alpha)\le 2(16\cdot13^3)^3\alpha^6
\qquad (0\lt\alpha\le 1/(80\cdot13^3)).
```

Let $`p\ge5`$ be prime, $`x\in\mathbb T`$, and $`j=1,2,3`$. Use

```math
v_j(x)=\lfloor p^jx\rfloor\bmod p,\qquad
b_j(x)=\lfloor4\{p^j x\}\rfloor,\qquad
C(x)=b_1(x)+13 b_2(x)+169 b_3(x)+13^3 P(v(x)),
```

where $P$ is the cubic field norm represented in $`[0,p)`$. Set $`m=13^3p`$.

Write $`\Delta^3 f=-f_0+3f_1-3f_2+f_3`$ on a progression $`x_i=x+it`$ in the circle. Suppose $`\Delta^3 C\equiv0\bmod m`$. Each $`|\Delta^3 b_j|\le12`$. Successive reduction modulo 13 therefore gives $`\Delta^3 b_j=0`$ for all $j$ and $`\Delta^3 P(v)=0`$ modulo $p$.

At each scale set $`z_i=\{p^j x_i\}`$. Then $`\Delta^3 z`$ is an integer, and $`4z_i-b_j(x_i)\in[0,1)`$ implies $`|4\Delta^3 z|\lt4`$. Hence $`\Delta^3 z=0`$. The three increments of $z$ have the form $`\{p^j t\}-e_i`$ with $`e_i\in\{0,1\}`$. The equation $`e_0-2e_1+e_2=0`$ forces all three bits equal. Consequently the digits form an affine progression over $`\mathbb F_p`$. If its step is $h$, then $`6P(h)=0`$, so $`h=0`$ and all four points lie in one cell of length $`p^{-3}`$.

Choose $p$ between $`1/(16\cdot13^3\alpha)`$ and $`1/(8\cdot13^3\alpha)`$. The weighted error from vertical intervals of length $`\alpha`$ has absolute value strictly less than $`4\alpha\le1/(2m)`$ because the positive and negative weights each have mass four. The same count as in the theorem gives $`2p^{-3}\alpha^3`$, proving the displayed bound.

## Finite check

[The checker](verify.py) takes $`p=5`$. It computes the cubic norm independently by determinants and tests every affine line with every base point. It also covers all continuous horizontal progressions for this choice of prime. Here $C$ is constant on the 500 half-open cells of length $`1/500`$. Writing $`500x=a+u`$ and $`500t=b+w`$ with fractional parts $`u,w`$, the four indices are

```math
a+ib+\lfloor u+iw\rfloor\pmod{500}.
```

The last summand starts at zero with three successive increments in $`\{0,1\}`$. Enumerating all eight possibilities covers every cell boundary as well. These tests check the implication about digits. The assertion for all primes and the limit in the density statement rest on the written proof.
