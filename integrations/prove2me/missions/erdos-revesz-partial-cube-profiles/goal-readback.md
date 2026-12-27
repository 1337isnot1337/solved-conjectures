# Blind reconstruction of moving_cube_limits

For every natural number $`d`$ with $`3\le d`$, let $`\mu`$ be the walk law for this $`d`$. Write $`B=\mathbb R\cup\{\top\}`$ for the reals with a greatest element adjoined and $`E_d`$ for the space in dimension $`d`$.

There exist a real number $`g`$, a function $`\rho:\mathbb R\times B\to\mathbb R`$ and a function $`H:\mathbb R\times B\times E_d\to\mathbb R`$ satisfying all the following assertions. Write $`H_{p,b}(x)=H(p,b,x)`$.

**1.** $`g>0`$.

**2.** The series of real values of the measures of the zero-position events, indexed by all natural numbers including zero, has sum $`g`$:
```math
   \sum_{k=0}^{\infty}\mu\{\omega:\mathop{\mathrm{position}}(\omega,k)=0\}_{\mathbb R}=g.
```

**3.** For every real $`p`$ with $`0<p<1`$, both of the following hold.

For every $`b\in B`$ with $`0<b`$, the pair $`(\rho(p,b),H_{p,b})`$ satisfies the optimum condition for $`g,p,b`$, and $`\rho(p,b)\le\rho(p,\top)`$.

There exists a real number $`t>0`$ such that $`\rho(p,t)=\rho(p,\top)`$, with $`t`$ viewed in $`B`$, if and only if $`5\le d`$. The equivalence concerns the existence of such a $`t`$ for this $`p`$.

**4.** For $`\mu`$-almost every $`\omega`$, for every real $`p`$ with $`0<p<1`$, and for every $`b\in B`$ with $`0<b`$, make the following abbreviations. Let $`D(n)`$ be the radius at $`\omega,p,b,n`$. Write $`N(S,L)`$ for the near-limit condition at $`\omega,p,b,\rho(p,b)`$ applied to the statistic $`S`$ and target $`L`$. Write $`s_d(n)`$ for the scale at $`d,n`$. Then all of the following hold.

**1.** As $`n`$ tends to infinity through the natural numbers,
```math
      \frac{D(n)}{s_d(n)}\longrightarrow \rho(p,b).
```

**2.** As $`n`$ tends to infinity through the natural numbers,
```math
      \frac{(2D(n)+1)^d}{s_d(n)^d}\longrightarrow (2\rho(p,b))^d.
```
In both limits $`D(n)`$ is cast to a real before the displayed arithmetic.

**3.** The near-limit condition holds with target $`1/2`$ for the following statistic, independent of the last two arguments:
```math
      N\!\left((n,z,i,j)\longmapsto
         \frac{\log(1+\|\mathop{\mathrm{asVector}}(z)\|)}{\log n},\ \frac12\right).
```

**4.** For every continuous $`\varphi:E_d\to\mathbb R`$ with compact support, both near-limit conditions hold, in the following order:
```math
      N\!\left(\mathop{\mathrm{occupation}}(\omega,\varphi),
          \ \int_{E_d}\varphi(x)\,H_{p,b}(x)^2\,dx\right)
```
and
```math
      N\!\left(\mathop{\mathrm{traceStat}}(\omega,\varphi),
          \ \int_{E_d}\varphi(x)\,\mathop{\mathrm{traceDensity}}(g,H_{p,b},x)\,dx\right).
```

The almost-everywhere quantifier in assertion 4 precedes the choices of $`p`$, $`b`$ and $`\varphi`$. The same $`g,\rho,H`$ serve throughout.
