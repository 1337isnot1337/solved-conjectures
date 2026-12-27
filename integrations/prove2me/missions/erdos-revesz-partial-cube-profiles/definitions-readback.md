# Blind reconstruction of the definitions

Use $`\mathbb N=\{0,1,\ldots\}`$. For $`d\in\mathbb N`$, put $`I_d=\{0,\ldots,d-1\}`$. Write $`\#`$ for finite cardinality.

**Steps, Site, Space.** A step sequence is a map $`\omega:\mathbb N\to I_d\times\{\mathrm{false},\mathrm{true}\}`$. A site belongs to $`\mathbb Z^{I_d}`$. The ambient space $`E_d`$ is $`\mathbb R^{I_d}`$ with the Euclidean norm.

**walkLaw.** Given $`d\in\mathbb N`$ with $`3\le d`$, take the infinite product over $`k\in\mathbb N`$ of the uniform probability measure on $`I_d\times\{\mathrm{false},\mathrm{true}\}`$. Thus the axis and sign are independently uniform, with independent choices at different steps.

In the definitions below $`d`$ is an implicit natural number unless explicitly supplied.

**position.** Given $`\omega`$ and $`n\in\mathbb N`$, let $`X_n(\omega)`$ be the site whose coordinate $`i`$ is the sum over $`0\le k<n`$ of the following integers. A step on axis $`i`$ contributes $`1`$ for true and $`-1`$ for false. Every other step contributes $`0`$. Thus $`X_0=0`$, and step $`k`$ takes the walk from time $`k`$ to time $`k+1`$.

**cube.** For a site $`z`$ and $`r\in\mathbb N`$, $`C(z,r)`$ is the finite set of sites with coordinates $`z_i+a_i-r`$, as $`a`$ ranges over all maps from $`I_d`$ to $`\{0,\ldots,2r\}`$. Both ends of each integer interval $`[z_i-r,z_i+r]`$ belong to it.

**asVector.** For a site $`z`$, write $`\iota(z)\in E_d`$ for the vector obtained by casting each coordinate to a real number.

**scale.** For $`d,n\in\mathbb N`$ set
```math
s_d(n)=(\log n)^{1/(d-2)},
```
using the real logarithm of the real cast of $`n`$, real subtraction and division in the exponent, and real exponentiation.

**Qualifies.** Given $`\omega`$, $`p\in\mathbb R`$, $`b\in\mathbb R\cup\{\top\}`$, $`n,r\in\mathbb N`$, a site $`z`$ and $`i,j\in\mathbb N`$, write $`J_{ij}=[i,j]\cap\mathbb N`$ and $`V_{ij}=\{X_k(\omega):k\in J_{ij}\}`$. The tuple qualifies precisely when all the following hold, in order.

**1.** $`1\le i`$, $`i\le j`$ and $`j\le n`$.

**2.** For every $`t\in\mathbb R`$, if $`b`$ is the image of $`t`$ in $`\mathbb R\cup\{\top\}`$, then $`\#J_{ij}\le t\,s_d(n)^d`$. Both endpoints count. For $`b=\top`$ this condition places no length restriction, so the entire interval from $`1`$ to $`n`$ is allowed.

**3.** $`p\,\#C(z,r)\le\#(C(z,r)\cap V_{ij})`$. Repeated visits give only one site in this count.

**radius.** For $`\omega,p,b,n`$ the radius is the supremum in $`\mathbb N`$ of all $`r\in\mathbb N`$ for which there exists a site $`z`$ and there exist $`i,j\in\mathbb N`$ such that $`(\omega,p,b,n,r,z,i,j)`$ qualifies. Every lattice site is an eligible centre. The empty supremum is zero.

**traceDensity.** For a real $`g`$, a function $`h:E_d\to\mathbb R`$ and $`x\in E_d`$, set
```math
q_{g,h}(x)=1-\exp\!\left(\frac{-h(x)^2}{g}\right).
```

**Feasible.** Given $`g,p\in\mathbb R`$, $`b\in\mathbb R\cup\{\top\}`$, $`a\in\mathbb R`$ and $`h:E_d\to\mathbb R`$, feasibility means the conjunction below. Use volume on $`E_d`$ throughout. Unrestricted integrals are over $`E_d`$.

**1.** $`0<a`$.

**2.** $`0\le h(x)`$ for almost every $`x`$.

**3.** $`h`$ belongs to $`L^{q}`$, where $`q`$ is the extended nonnegative real obtained by applying the nonnegative real conversion to $`2d/(d-2)`$ computed in $`\mathbb R`$. This is the critical integrability condition fixing the representative at infinity for $`d\ge3`$.

**4.** There exists a map $`G`$ from $`E_d`$ to the space of continuous real linear functionals on $`E_d`$ such that $`G\in L^2`$, for every $`v\in E_d`$ and every $`\varphi:E_d\to\mathbb R`$ of class $`C^1`$ with compact support one has
```math
   \int h(x)\,D\varphi(x)[v]\,dx=-\int G(x)[v]\,\varphi(x)\,dx,
```
and $`\int\|G(x)\|^2\,dx\le 2d`$, with the operator norm on functionals.

**5.** For every real $`t`$, if $`b`$ is the image of $`t`$, then $`h\in L^2`$ and $`\int h(x)^2\,dx\le t`$. This imposes no $`L^2`$ condition on $`h`$ when $`b=\top`$.

**6.** $`p(2a)^d\le\displaystyle\int_{\{y\in E_d:\ \forall k\in I_d,\ |y_k|\le a\}}q_{g,h}(x)\,dx`$.

**Optimum.** For $`g,p,b`$ as above, $`\rho\in\mathbb R`$ and $`H:E_d\to\mathbb R`$, first require feasibility at $`(\rho,H)`$. For every $`a\in\mathbb R`$ and every $`h:E_d\to\mathbb R`$, feasibility at $`(a,h)`$ for the same $`g,p,b`$ must imply both $`a\le\rho`$ and, if $`a=\rho`$, $`h(x)=H(x)`$ for almost every $`x`$.

**NearLimit.** Given $`\omega,p,b,\rho`$, a real statistic $`S(n,z,i,j)`$ of a natural number, a site and two natural numbers, and $`L\in\mathbb R`$, require the following. For every real $`\varepsilon>0`$ there exists a real $`\delta>0`$ such that for all sufficiently large $`n\in\mathbb N`$, for every $`r\in\mathbb N`$, every site $`z`$ and every $`i,j\in\mathbb N`$, qualification of $`(\omega,p,b,n,r,z,i,j)`$ implies
```math
\left|\frac{r}{s_d(n)}-\rho\right|<\delta
\quad\Longrightarrow\quad |S(n,z,i,j)-L|<\varepsilon.
```
The same $`\delta`$ and eventual threshold work for all those witnesses.

**weight.** For $`\varphi:E_d\to\mathbb R`$, $`n\in\mathbb N`$ and sites $`z,x`$, put
```math
w_\varphi(n,z,x)=\varphi\!\left(s_d(n)^{-1}\,\iota(x-z)\right).
```

**occupation.** For $`\omega,\varphi,n,z,i,j`$ the statistic is
```math
\frac{\sum_{k\in J_{ij}} w_\varphi(n,z,X_k(\omega))}{s_d(n)^d}.
```
Every visit counts separately, including visits outside the qualifying cube.

**traceStat.** For $`\omega,\varphi,n,z,i,j`$ the statistic is
```math
\frac{\sum_{x\in V_{ij}}w_\varphi(n,z,x)}{s_d(n)^d}.
```
Each distinct site visited during the interval contributes once, including sites outside the cube.
