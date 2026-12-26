# G1 · Blind English readback of the theorem

Theorem `Prove2MeErdosReveszCubeDeadlines.sharp_deadline_and_window_limits`

## Quantifiers and scales

Fix any natural dimension $`d\ge3`$. Let $`\mu`$ be the product law of independent uniform choices among the $`2d`$ signed coordinate steps on $`\mathbb Z^d`$. Write $`S_j`$ for the sum of the first $`j`$ steps, with $`S_0=0`$. Write $`Q_r(z)`$ for the lattice sites whose coordinates differ from those of $`z`$ by at most $`r`$ each. All time indices and lattice radii are natural numbers including zero, and all logarithms are natural.

There exist two real numbers $`g,a_*`$ and three functions $`C,I,\rho:\mathbb R\to\mathbb R`$ such that all the assertions below hold together. Put
```math
A(s)=2gC(s),\qquad a_0=2g\,2^d,\qquad
b(n)=\left(\frac{(d-2)\log n}{A(0)\log(\log n)}\right)^{1/(d-2)}.
```
Use the real power in $`b`$, with real subtraction in both occurrences of $`d-2`$. Write
```math
K(r)=r^{d-2}\log r,\qquad L(u)=u^d\log u.
```
These expressions use the total real operations of the definitions, including division by zero giving zero, $`\log 0=0`$ and $`\log x=\log |x|`$ for negative $`x`$. Limits in $`r`$ and $`n`$ below are along the natural numbers tending to infinity.

## Return sum, energies and slopes

The number $`g`$ is positive, and the family
```math
\big(\mu\{\omega:S_j(\omega)=0\}\big)_{j\in\mathbb N}
```
of real probabilities has sum $`g`$, including the term at time zero. In the stated sum convention the sums over finite subsets of $`\mathbb N`$ converge to $`g`$ as those subsets increase under inclusion.

One has $`C(0)>0`$. For every real $`s\ge0`$, $`C(s)`$ is the greatest lower bound in $`\mathbb R`$ of the energies
```math
\int_{\mathbb R^d}\left(\frac{\|Df(x)\|_{\mathrm{op}}^2}{2d}+s f(x)^2\right)\,dx
```
over all compactly supported real-valued $`C^1`$ functions on $`\mathbb R^d`$ equal to one everywhere on the closed cube $`[-1,1]^d`$. The derivative norm is the Euclidean operator norm and the measure is Euclidean volume.

Consider the set of slopes
```math
H=\left\{\frac{A(s)-A(0)}s:s\in\mathbb R,\ s>0\right\}.
```
If $`d\le4`$, this set is unbounded above. If $`d\ge5`$, then $`a_0<a_*`$ and $`a_*`$ is the least upper bound of $`H`$.

## The function I

For real $`\alpha`$, put $`D_\alpha=\{A(s)-s\alpha:s\in\mathbb R,\ s\ge0\}`$.

For every $`\alpha\le a_0`$, $`D_\alpha`$ is unbounded above.

For every $`\alpha>a_0`$, $`I(\alpha)`$ is the least upper bound of $`D_\alpha`$, and
```math
  I(\alpha)=A(0)\quad\Longleftrightarrow\quad d\ge5\ \text{and}\ a_*\le\alpha.
```

The function $`I`$ is continuous on $`(a_0,\infty)`$ and strictly decreasing on
$`\{\alpha:a_0<\alpha\text{ and }(d\le4\text{ or }\alpha\le a_*)\}`$.
Its limits are
```math
  \lim_{\alpha\downarrow a_0}I(\alpha)=+\infty,\qquad
  \lim_{\alpha\to+\infty}I(\alpha)=A(0).
```

## Covering the fixed cube

Say a family $`p(r,y)`$ has logarithmic cost $`c`$ if for every real $`\varepsilon>0`$ there exists a natural $`R`$ such that for every natural $`r\ge R`$,
```math
\exp(-(c+\varepsilon)K(r))\lt p(r,0)
\quad\text{and}\quad
\forall y\in\mathbb Z^d,\quad p(r,y)<\exp(-(c-\varepsilon)K(r)).
```

For every function $`T:\mathbb N\to\mathbb R`$ with $`T(r)\ge0`$ for every $`r`$, put
```math
q(r)=\frac{T(r)}{L(r)},\quad
p_T(r,y)=\mu\{\omega:\forall x\in Q_r(0),\ \exists j\in\mathbb N,\ j\le T(r)\ \land\ y+S_j(\omega)=x\}.
```
The deadline is inclusive and the visit at time zero is eligible. The following implications hold for this same $`T`$.

**1.** For every real $`\alpha>0`$, if $`q(r)\to\alpha`$, both of the following hold.

If $`\alpha\le a_0`$, then for every real $`M>0`$ there exists a natural $`R`$ such that for all natural $`r\ge R`$ and all sites $`y`$, $`p_T(r,y)<\exp(-M K(r))`$.

If $`a_0<\alpha`$, then $`p_T`$ has logarithmic cost $`I(\alpha)`$.

**2.** If $`q(r)\to+\infty`$, then $`p_T`$ has logarithmic cost $`A(0)`$.

In addition, the unrestricted family
```math
p_\infty(r,y)=\mu\{\omega:\forall x\in Q_r(0),\ \exists j\in\mathbb N,\ y+S_j(\omega)=x\}
```
has logarithmic cost $`A(0)`$.

## The function ρ

For every real $`\beta>0`$ and every real $`u`$,
```math
u=\rho(\beta)\quad\Longleftrightarrow\quad
u>0,\quad a_0u^d<\beta,\quad
u^{d-2}I(\beta/u^d)=A(0)
```
where all three conditions on the right must hold together. For every such $`\beta`$,
```math
\rho(\beta)\le1,\qquad
\rho(\beta)=1\quad\Longleftrightarrow\quad d\ge5\ \text{and}\ a_*\le\beta.
```
The function $`\rho`$ is continuous on $`(0,\infty)`$, strictly increasing on
$`\{\beta:0<\beta\text{ and }(d\le4\text{ or }\beta\le a_*)\}`$, and tends to one as $`\beta\to+\infty`$.

## Windows and maximizing centres

For a path $`\omega`$ and natural $`n,w,r`$, a centre at radius $`r`$ must belong to $`\{S_k:1\le k\le n\}`$ and satisfy
```math
\exists i,j\in\mathbb N,\quad 1\le i\le j\le n,\quad j-i\le w,\quad
Q_r(z)\subseteq\{S_k:i\le k\le j\}.
```
Here $`z`$ denotes the centre. The window includes both endpoints and may consist of one time. Let $`R_{n,w}`$ be the largest $`r\in\{0,\ldots,n\}`$ admitting a centre, with value zero if the set is empty. Let $`M_{n,w}`$ be the set of all centres at radius $`R_{n,w}`$.

For **every** path $`\omega`$, every natural $`n\ge1`$ and every natural $`w`$, the set $`M_{n,w}`$ is nonempty.

For **$`\mu`$-almost every path, simultaneously for every function** $`w:\mathbb N\to\mathbb N`$, put
```math
h(n)=\frac{w(n)}{L(b(n))}=\frac{w(n)}{b(n)^d\log b(n)}.
```
Both of the following implications hold on that path.

**1.** For every real $`\beta>0`$, if $`h(n)\to\beta`$, the two conclusions below hold with $`u=\rho(\beta)`$.

**2.** If $`h(n)\to+\infty`$, the two conclusions below hold with $`u=1`$.

The two conclusions for the specified $`u`$ are

$`R_{n,w(n)}/b(n)\to u`$.

For every real $`\varepsilon>0`$, there is a natural $`N`$ such that for all natural $`n\ge N`$ and every $`z\in M_{n,w(n)}`$,
```math
  \left|\frac{\log(1+\|z\|_2)}{\log n}-\frac12\right|<\varepsilon,
```
where the norm is taken after embedding the lattice site in real Euclidean space.
