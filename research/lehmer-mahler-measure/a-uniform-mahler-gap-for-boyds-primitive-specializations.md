# A uniform Mahler gap for Boyd's primitive specializations

Let $`B(X,Y)=(1+X)(1+XY^2)+(1+X+X^2)Y`$. For coprime integers $`a,b`$ with $`a,b,a+b`$ nonzero, their absolute values in increasing order are $`u,v,u+v`$, where $`1\le u\le v`$. Every noncyclotomic monic irreducible factor $`f`$ of $`B(T^a,T^b)`$, normalized by a Laurent monomial, satisfies
```math
        d=\deg f\ \ge\ \frac v{35},
        \qquad M(f)\ \ge\ (19/7)^{1/2660}>1 .
```
In particular every such factor of $`B(T,T^n)`$ has degree at least $`n/35`$ for $`n\ge1`$. Each primitive section has at most $`140`$ noncyclotomic factors, counted with multiplicity. The primitive directions where one of the three forms vanishes give $`2T^2+3T+2`$ up to a Laurent monomial, of measure two. [Boyd family, factor asymptotics and cyclotomic classification](expanding-places-and-factor-degrees-at-boyds-small-limit-point.md).

## The exterior roots

Dividing $`B`$ by $`XY`$ gives the sum of $`1`$, $`X^{\pm1}`$, $`Y^{\pm1}`$ and $`(XY)^{\pm1}`$. Thus the normalized specialization equals the degree-$`L`$ polynomial $`F`$ for $`(a,b)=(u,v)`$, where $`L=2(u+v)`$. It is monic with constant term one. For an exterior root $`x`$ write $`R=|x|`$ and $`z=x^u`$. Among the seven exponents, counted with repetitions, the largest is $`L`$, the next is $`L-u`$, and the other five are at most $`L-v`$. Hence
```math
                         R^v(1-R^{-u})\le5 .
```
This gives $`s=v\log R\le\log(10v/u)`$. For $`u\log R\ge1`$ we have $`e^s<10`$. Otherwise $`se^s\le10v/u`$, by $`1-e^{-t}\ge t/2`$ for $`0\le t\le1`$. Dimitrov's house bound supplies a conjugate with $`\log R\ge(\log2)/(4d)`$. For $`v\le40u`$ it follows that $`d\ge v/35`$, since $`400^4<2^{35}`$. [Dimitrov, Theorem 1](https://arxiv.org/abs/1912.12545).

Suppose $`v\ge40u`$. Then $`|z|\le5/4`$ at every exterior root, since $`(5/4)^{40}(1-4/5)>5`$. Write $`w=x^v\sqrt z`$. The curve equation, using $`|w|\ge1`$, gives
```math
  w+w^{-1}=-\frac{1+z+z^2}{\sqrt z(1+z)},\qquad
  R^v|1+z|\le\frac{|1+z|}{\sqrt{|z|}}+
                   \frac{|1+z+z^2|}{|z|}\le\frac{11}{2}.
```
Here $`z=-1`$ is impossible. For $`j=2,4`$ we have $`|1-z^j|\le(1+|z|)(1+|z|^2)|1+z|`$. Thus
```math
                  R^v|1-z^j|\le\frac{11}{2}\frac94\frac{41}{16}<32 .
\tag{1}
```

## The integral square root

For a root $`x`$ of $`f`$, let $`f_j`$ be the characteristic polynomial of multiplication by $`x^j`$ on $`\mathbb Q(x)`$, and set $`f_j^*(t)=t^d f_j(1/t)`$. The square root of $`f_2^*(t)f_4^*(t)`$ with constant term one has integral Taylor coefficients at zero. [Dimitrov, Proposition 2.2 and Section 5](https://arxiv.org/abs/1912.12545).

This series is nonrational. Indeed no nontorsion $`x`$ has both $`x`$ and $`-x`$ among the roots of $`F`$. If $`u`$ is even and $`v`$ odd, subtracting $`B(z,x^v)=B(z,-x^v)=0`$ gives $`z^2+z+1=0`$. If $`v`$ is even, interchange $`X,Y`$ by symmetry. If both are odd, subtract the simultaneous sign-translates of $`B/(XY)`$ to get $`(X+Y)(1+1/(XY))=0`$ for $`X=x^u,Y=x^v`$. Either equality forces torsion, with $`X+Y=0`$ impossible when $`u=v`$. Thus squaring is injective on the conjugates of $`x`$, and $`f_2`$ is irreducible of degree $`d`$. If $`f_2f_4`$ were a square, $`f_2`$ would divide $`f_4`$ and equal degrees would give $`f_2=f_4`$. The roots of those polynomials have distinct absolute logarithmic heights $`2h(x)`$ and $`4h(x)`$.

## The deformed radial slits

Set $`\theta=4u/(v+4u)`$, $`\varepsilon=\theta/u`$ and $`S=\{Z:Z^u\in[0,1]\}`$. On the Riemann sphere minus $`S`$ define, with the principal logarithm,
```math
                   \Phi(Z)=Z(1-Z^{-u})^{\theta/u}.
```
This has a simple pole at infinity and $`\Phi(Z)/Z\to1`$. The two boundary values on each spoke $`Z=\rho e^{2\pi i k/u}`$ of $`S`$ lie on rays with angles $`2\pi k/u\pm\pi\theta/u`$. Their moduli satisfy
```math
   \rho^{1-\theta}(1-\rho^u)^{\theta/u}
   \le\big((1-\theta)^{1-\theta}\theta^\theta\big)^{1/u}<1 .
```
Both endpoint limits are zero since $`0<\theta<1`$. Add the $`2u`$ corresponding unit segments to the segments from zero to $`\Phi(x^j)`$ for every conjugate $`x`$ and $`j=2,4`$ with $`x^j\notin S`$. The resulting radial tree $`K'`$ has segment lengths at most $`32^\varepsilon`$. The endpoint inequality for $`R=|x|>1`$ follows from (1):
```math
 |\Phi(x^j)|^{1/\varepsilon}
 =R^{ju(1/\theta-1)}|1-z^j|
 =R^{jv/4}|1-z^j|\le32 .
```
For $`R\le1`$ the same expression is at most two.

Let $`\Omega'`$ be the complement of $`K'`$ in the sphere. Its full preimage $`\Omega`$ under $`\Phi`$ in the sphere minus $`S`$ maps properly to $`\Omega'`$. Indeed a sequence tending to $`S`$ has all its image limit points on the specified boundary segments. A proper nonconstant holomorphic map has locally constant total multiplicity over the target, counting the preimages in all components. The connected target contains infinity and its only preimage is the simple pole at infinity. Thus $`\Omega`$ maps conformally onto $`\Omega'`$. For $`K`$ the complement of $`\Omega`$, the normalization at infinity gives $`\mathrm{cap}(K)=\mathrm{cap}(K')`$ through the exterior conformal radius. This $`K`$ contains zero and all $`x^2,x^4`$. The integral series above in $`t=1/Z`$ therefore has single-valued analytic continuation throughout the simply connected $`\Omega`$.

Bertrandias's rationality criterion forces $`\mathrm{cap}(K)\ge1`$. Dubinin's inequality bounds the capacity of a union of at most $`m`$ radial segments of lengths at most $`A`$ by $`A4^{-1/m}`$. Taking $`m=2d+2u`$ gives
```math
       1\le32^\varepsilon4^{-1/(2d+2u)},\qquad
       d\ge\frac{v-16u}{20}\ge\frac{3v}{100}>\frac v{35}
                 \quad (v\ge40u).
```
Together with the bound for $`v\le40u`$ this proves the degree assertion. [Dimitrov, Theorem 3 (Dubinin) and Corollary 5 (Bertrandias)](https://arxiv.org/abs/1912.12545).

## The measure bound

For $`d>304`$, the Frobenius norm bound for this curve gives
```math
            \log M(f)\ge\frac{d}{19L}\log(19/7)
                     \ge\frac{1}{2660}\log(19/7).
```
Indeed the absolutely irreducible curve $`B(X,Y)=0`$ has no common component with $`B(X^{19},Y^{19})=0`$. At $`X=1`$ the two $`Y`$-values are reciprocal nontorsion roots of $`2Y^2+3Y+2`$. Bézout and $`\gcd(u,v)=1`$ give $`F(x^{19})\ne0`$ once $`d>4\cdot76`$. This algebraic integer belongs to $`19\mathcal O_{\mathbb Q(x)}`$ by Frobenius, while its norm in absolute value is at most $`7^d M(f)^{19L}`$. Finally $`L\le4v`$. For $`d\le304`$ the house bound gives $`M(f)\ge2^{1/1216}>(19/7)^{1/2660}`$. [Details of the curve and norm calculation](expanding-places-and-factor-degrees-at-boyds-small-limit-point.md).

The estimate retains the factor $`1+z`$ near the singularity. On other curves whose leading edge polynomial divides a fixed power of $`1-z^m`$, the same method can use the spokes over the $`m`$th roots of unity once an analogue of (1) and the nonrationality of the integral series are established. Edge roots away from the unit circle require a separate argument. The ordinary house estimate gives a logarithmic loss for nearly parallel directions. [Garoufalidis and Jeon, Sections 2–4](https://doi.org/10.1112/blms.13059).
