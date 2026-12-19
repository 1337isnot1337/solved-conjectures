# Separation from an integer for a harmonic interval

Let $`H_j=\sum_{i=1}^j 1/i`$, with $H_0=0$. Throughout, logs are natural. Fix

```math
6/7\lt\theta\lt1,\qquad 1-\theta\lt\sigma\lt 1/7.
```

For an integer $b$ tending to infinity write

```math
B=\log b,\qquad L=\log B,\qquad D=\lfloor L^\sigma\rfloor.
```

**Theorem.** For all sufficiently large $b$, all $`1\le a\le b`$ and all integers $`1\le m\le B\exp(-L^\theta)`$,

```math
|H_b-H_{a-1}-m|\gt b^{-2D}.
```

[Application to Erdős 288](README.md) · [Small exact checks](check.py)

The proof uses many monomials in the two endpoints. We give each monomial several copies, each paired with a different exponential frequency. After expansion there are order $D^3$ columns but only order $D^2$ Taylor conditions per derivative. The main difficulty is that a small solution of the Taylor system can have dependent components. Section 3 chooses subspaces in which every possible dependence leaves enough Taylor conditions. Section 2 separately excludes small polynomial relations between the endpoints.

## 1. Setup and elementary estimates

For the proof, assume a sequence of violations with $`b\to\infty`$. Set $p=b$, $q=a-1$ and $t=e^m$. Since $`m=o(B)`$, integral comparison first gives $`q\ge1`$ eventually and

```math
\log q=B-m+O(1),\qquad p/q=t(1+O(1/q)).
```

In fact $`D^A m=o(B)`$ for every fixed $A$, and $`D L^{\theta-1}\to\infty`$. We will often use $`\exp(D^{O(1)})=b^{o(1)}`$. The logarithmic height of a rational number means the log of the maximum of one and the absolute values of its reduced numerator and denominator.

Here are three elementary estimates used below.

1. **Small solutions.** For $r$ homogeneous integer equations in $N$ variables, with entries bounded by $`e^h`$ and $`r\le(1-\eta)N`$ for $`0\lt\eta\le1`$, there is a nonzero integer solution of log maximum norm at most $`O((h+\log(2N))/\eta)`$. Compare the $`(T+1)^N`$ vectors in the integer box from zero to $T$ with at most $`(1+2NTe^h)^r`$ images, taking $`\log T`$ a sufficiently large constant times this bound. Subtract two vectors of equal image. The same statement holds using the rank as $r$ by selecting independent rows.
2. **Wronskians.** The Wronskian of $l$ independent functions $`e^{\lambda z}A(z)`$ with constant frequencies and polynomial degrees at most $n$ is an exponential times a nonzero polynomial of degree at most $ln$. Factor out the exponentials by columns. For nonvanishing, choose a basis of the analytic germs with distinct leading orders at zero. The leading determinant is a nonzero Vandermonde times the product of the leading coefficients. A constant change of basis scales the Wronskian by a nonzero constant. If the span contains $s$ independent functions vanishing to order at least $u$ at zero, the polynomial therefore vanishes there to order at least $`s(u-l+1)`$. At any $`m\ne0`$ its order is at most $`ln-s(u-l+1)`$. If the actual order is $h$, derivatives through $`h+l-1`$ at $m$ separate the span. Indeed differentiating the Wronskian $h$ times there gives a nonzero sum of determinants with derivative indices at most $`h+l-1`$.
3. **Taylor tails.** Write each polynomial in the form $`A(z)=\sum_{i=0}^n a_i z^i/i!`$. If $`|a_i|\le e^h`$ and $`0\le\lambda\le R`$, the derivative of order $v$ of $`e^{\lambda z}A(z)`$ at zero is bounded by $`e^h(R+1)^v`$ by the binomial theorem. Thus a sum $F$ of such terms with scalar weights of total absolute value $W$ and order at least $u$ at zero satisfies, for $`j\lt u`$ and $`u-j\ge 2(R+1)m`$,

```math
|F^{(j)}(m)|\le
  2We^h(R+1)^j
  \left(\frac{e(R+1)m}{u-j}\right)^{u-j}.
```

This follows by bounding the differentiated tail by twice its first majorant term. For integer $`a_i,\lambda,m`$ we also have, with $`\partial=d/dz`$,

```math
n!(\partial+\lambda)^j A(m)\in\mathbb Z,\qquad
|n!(\partial+\lambda)^j A(m)|\le n!e^{h+m}(R+1)^j.
```

The second inequality uses the bound $`e^{h+m}`$ for each ordinary derivative of $A$ at $m$.

## 2. No small polynomial relation

For any fixed constant $C$, there is no nonzero integer polynomial $P$ of degree at most $D$ and log maximum coefficient at most

```math
H=C B D^5\log(2D)/L
```

with $`|P(t)|\le e^{-B/2}`$ for large $b$. In particular $`D^2 H=o(B)`$ since $`7\sigma\lt1`$.

To see this, put

```math
M=D^2,\qquad n_0=\left\lfloor\frac{B}{10DL}\right\rfloor,
\qquad u_0=\lfloor (M+1/2)n_0\rfloor.
```

Choose divided-power polynomials $`A_0,\ldots,A_M`$ of degree at most $n_0$, with integer divided-power coefficients, not all zero, such that

```math
F(z)=\sum_{h=0}^M e^{hz}A_h(z)
```

vanishes to order at least $u_0$ at zero. There are $u_0$ equations on $`(M+1)(n_0+1)`$ unknowns. The entries in derivative row $v$ are $`\binom{v}{i}h^{v-i}`$ for $`i\le v`$, zero otherwise. Their logarithmic sizes are at most $`u_0\log(M+1)`$. The unused fraction of variables is at least $`1/(2(M+1))`$, so estimate 1 gives coefficient log size

```math
h_0=O(M^2 n_0\log(M+1))=o(B/D).
```

Distinct real exponentials times nonzero polynomials are independent, by comparing growth on the positive real line. All $M+1$ polynomials must be nonzero. Otherwise estimate 2 applied to at most $M$ terms and their sum $F$ gives $`u_0\le M n_0+M-1`$, which is impossible. For the full Wronskian its order at $m$ is at most $`(M+1)n_0-u_0+M`$. As $`n_0\gg M`$ with ratio tending to infinity, derivatives through $n_0$ suffice. Consequently the integer rows

```math
R_j=\big(n_0!(\partial+h)^j A_h(m)\big)_{h=0}^M,\qquad 0\le j\le n_0,
```

span the whole space. Removing the nonzero column factors $e^{hm}$ does not affect the rank. By estimate 3 their entries have log size at most $`B/(10D)+o(B/D)`$. Also

```math
R_j\cdot(1,t,\ldots,t^M)=n_0! F^{(j)}(m),
\qquad |n_0! F^{(j)}(m)|\le e^{-B}
```

for large $b$. Indeed $`u_0-j\gg M n_0`$ and

```math
\log\frac{u_0-j}{e(M+1)m}\ge L^\theta-O(\log L).
```

The negative log contribution has order at least $`M n_0 L^\theta`$, whose ratio to $B$ tends to infinity. All positive log contributions are $O(B)$.

Suppose the small $P$ exists. Take the $`M-D+1`$ independent coefficient rows of $`X^iP(X)`$ for $`0\le i\le M-D`$, padded through degree $M$. Adjoin $D$ of the rows $R_j$ to form a nonsingular integer matrix. Replace its first column by its product with $`(1,t,\ldots,t^M)^{\mathsf T}`$. The determinant is unchanged. All entries of the new column are at most $`e^{-B/2+o(B)}`$ in absolute value, using $`Mm=o(B)`$. Expansion of the determinant bounds its log absolute value by

```math
-B/2+o(B)+\log((M+1)!)+(M+1)H+B/10+o(B)\lt 0,
```

a contradiction.

It follows that **no nonzero integer polynomial of total degree at most $D$ and coefficient log size at most $H$ vanishes at $`(p,q)`$**. If such a polynomial has degree $d$, write its leading homogeneous part as $`q^d P(p/q)`$. Divide the vanishing identity by $q^d$. The lower-degree terms have total size at most $`e^{-B+o(B)}`$ since $`Dm+H=o(B)`$. Replacing $p/q$ by $t$ changes the leading polynomial by at most $`e^{-B+o(B)}`$ by the same bounds and the endpoint estimate in Section 1. This contradicts the assertion just proved.

## 3. Choosing subspaces with a controlled dimension ratio

We will use injective rational maps $`C_\lambda:\mathbb C^s\to\mathbb C^r`$, one for each integer $`0\le\lambda\le D`$, with $`s,r=O(D^2)`$ and entries of logarithmic height $`D^{O(1)}`$. For tuples of linear subspaces $`U_\lambda\subseteq\mathbb C^s`$ not all zero, maximize

```math
\rho=\frac{\sum_\lambda\dim U_\lambda}
               {\dim\sum_\lambda C_\lambda U_\lambda}.
```

There are finitely many possible values and the denominator is positive. Fix a maximizing tuple with largest total dimension. We prove that it admits **integer bases for the complex spans** with coefficient log size at most $`\exp(O(D^5))=B^{o(1)}`$.

First the tuple is unique. For any tuple $V$ let $f(V)$ be its total dimension minus $`\rho`$ times the dimension of its image sum. Then $`f(V)\le0`$, including at zero. The image sum of componentwise intersections is contained in the intersection of image sums. The dimension formula gives

```math
f(U+V)+f(U\cap V)\ge f(U)+f(V).
```

Two maximizing tuples therefore have a maximizing sum. Maximal total dimension proves uniqueness.

Set $`Y=\sum C_\lambda U_\lambda`$. Represent each space and $Y$ by a matrix of basis columns, normalized to the identity on some fixed invertible set of rows chosen from that space. In these charts the inclusions $`C_\lambda U_\lambda\subseteq Y`$ are quadratic equations in the entries. Indeed a vector $v$ belongs to $Y$ precisely when it is the basis matrix of $Y$ times the vector of entries of $v$ on its chosen rows. Any solution of these equations has exactly the prescribed component dimensions because of the identity rows. The sum of images cannot have dimension below $`\dim Y`$, by maximality of the ratio. Thus the complex solution is unique, including the normalized matrix of $Y$. After clearing denominators we have polynomially many integer equations $`f_i(x)=0`$ of degree at most two, of coefficient log size $`D^{O(1)}`$, in

```math
K\le(D+1)s^2+r^2=O(D^5)
```

unknowns.

Here is a height argument to keep this choice uniform as $D$ grows. If there are no unknowns, the assertion is immediate. The unique solution $`x^*`$ is real by conjugation. For real $T\gt0$, minimize

```math
g(x)+\frac{1}{6T}\sum_{i=1}^K x_i^6,\qquad
g=\sum_j f_j^2,
```

on real space. A minimizer $x(T)$ exists by coercivity. Comparison with $`x^*`$ bounds the sum of sixth powers independently of $T$ and gives $`g(x(T))\to0`$. Thus $`x(T)\to x^*`$ as $`T\to\infty`$ by uniqueness.

At the minimizer, $`x_i^5=-T\partial_i g(x)`$. Take the column of all $`5^K`$ monomials whose individual exponents are at most four. Multiplying its entries by a fixed $x_i$ and repeatedly using the last identities expresses the result as a matrix $M_i(T)$ times the column, evaluated at the minimizer. These are identities of values, so no uniqueness of reduction is needed. Each replacement decreases total degree by at least two, and the starting degree is at most $`4K+1`$. The entries of $M_i$ are integer polynomials in $T$ of degree $O(K)$ with coefficient log size $`D^{O(1)}`$. Indeed each substitution uses polynomially many terms of such log size, and every branch has length at most $`4K+1`$.

The column includes one, so $`x_i(T)`$ is a root of $`\det(XI-M_i(T))`$. This is a nonzero integer polynomial in $X,T$, monic in $X$. By determinant expansion its coefficient log size is at most $`5^K D^{O(1)}`$. Divide by its highest power of $T$ and take the limit. Its nonzero leading coefficient as a polynomial in $T$ vanishes at $`x_i^*`$. Thus all coordinates are algebraic. Every embedding of their number field into the complex numbers preserves the original system, hence fixes the tuple by uniqueness. All coordinates are rational. The rational root theorem gives the asserted log size, also after clearing the polynomially many denominators. This proves the uniform basis bound.

## 4. Expand the endpoint monomials

Let $`B_j`$ denote Bernoulli numbers. Define

```math
\Phi(z)=\frac z2-\sum_{j=1}^D \frac{B_{2j}}{2j}z^{2j},
\qquad g(x)=x\exp(\Phi(1/x)),\qquad w=g(q).
```

For positive integers $x$,

```math
H_x=\gamma+\log g(x)+
O\left(e^{D^{O(1)}}x^{-2D-2}\right).
```

This follows from the [digamma identity](https://dlmf.nist.gov/5.4.E14), [expansion](https://dlmf.nist.gov/5.11.E2) and [first omitted term bound](https://dlmf.nist.gov/5.11#ii) at $x$, using $`H_x=H_{x-1}+1/x`$. The Bernoulli numbers through index $`2D+2`$ have log heights $`D^{O(1)}`$, for instance by triangular elimination in their binomial recurrence. The assumed violation now gives

```math
g(p)=tw\big(1+O(b^{-2D+o(1)})\big).
```

Here the loss from replacing $q$ by $b$ in a negative power of order $D$ is only $`e^{O(D(m+1))}=b^{o(1)}`$.

For $`0\le i\le D`$ choose rational coefficients $`c_{iv}`$ so that

```math
\sum_{v=0}^{2D} c_{iv} z^v \exp((i-v)\Phi(z))
\equiv 1\pmod{z^{2D+1}}.
```

The system is unit triangular and $`c_{i0}=1`$. Its entries have log heights $`D^{O(1)}`$, by expanding the exponential to order $2D$ with a common denominator. So do the solutions by clearing denominators and bounding determinants. Evaluating at $`z=1/x`$ and multiplying by $x^i$ gives, for $`x=p,q`$,

```math
x^i=\sum_{v=0}^{2D} c_{iv} g(x)^{i-v}
       +O\left(e^{D^{O(1)}} x^{i-2D-1}\right).
```

For the remainder, take a circle of radius $`\exp(-D^{C_0})`$ with $C_0$ sufficiently large that all the exponential arguments have modulus below one there. The sum is bounded by $`\exp(D^{O(1)})`$ on the circle. Both evaluation points are eventually inside half the radius, so the power-series tail bound gives the displayed error.

Use all $`s=\binom{D+2}{2}`$ monomials $`p^i q^j`$ of total degree at most $D$. For each shift $`0\le\lambda\le D`$, multiply the two expansions, replace $g(p)$ by $tw$ and divide by $t^\lambda$. This gives

```math
t^{-\lambda}p^i q^j
=\sum_{h=-D}^D\sum_{k=-3D}^D
  C_\lambda[(h,k),(i,j)]\,w^h t^k
  +O(b^{-D+o(1)}).
```

Explicitly, the pair of indices $v,u$ in the expansions contributes $`c_{iv}c_{ju}`$ at

```math
h=i+j-v-u,\qquad k=i-v-\lambda
```

when $`h\ge-D`$. All terms of lower degree can be dropped at the stated precision since $`\log w=B-m+O(1)`$ and $`Dm=o(B)`$. The relative error of replacing $g(p)$ by $tw$ in powers is at most $`b^{-2D+o(1)}`$, multiplied by at most $`b^{D+o(1)}`$. The Taylor errors are smaller. All error estimates are uniform over the displayed indices.

For each fixed shift the leading entry in column $`(i,j)`$ is one at $`(i+j,i-\lambda)`$. The other entries have smaller $h$. Thus the maps are injective by taking the largest total degree present in a putative relation. They satisfy Section 3 with $`r=(2D+1)(4D+1)`$. Taking all columns and also using injectivity separately for each shift gives

```math
D/30\le\frac{(D+1)s}{r}\le \rho\le D+1.
```

## 5. Taylor conditions with dependent columns

Take the tuple from Section 3 with total dimension $N$ and image sum of dimension $`N/\rho`$. Put

```math
n=\left\lfloor\frac{DB}{4L}\right\rfloor,\qquad
\eta=\frac{1}{8N},\qquad u=\lfloor (1-\eta)\rho n\rfloor .
```

For each frequency $\lambda$ choose a vector $`A_\lambda(z)`$ of $s$ divided-power polynomials of degree at most $n$, with all coefficient vectors in $`U_\lambda`$. Impose vanishing to order at least $u$ at zero on the vector function

```math
F(z)=\sum_{\lambda=0}^D e^{\lambda z}C_\lambda A_\lambda(z).
```

Use the integer bases from Section 3. There are $`N(n+1)`$ unknowns and rank at most $`uN/\rho`$ because each derivative vector belongs to the image sum. This leaves a fraction at least $\eta$ free. After clearing the common denominators of the maps, the integer system has log entry sizes

```math
O\big(u\log(D+1)+\exp(O(D^5))+\log(n+1)\big)
=O(Dn\log(2D)).
```

Indeed the differentiated terms use the same binomial entries as in Section 2, and $`\exp(O(D^5))=B^{o(1)}`$. Estimate 1 and $`N\le (D+1)s=O(D^3)`$ give a nonzero choice with integer divided-power coefficients of log size at most

```math
H_1=O(D^4 n\log(2D))=O(BD^5\log(2D)/L).
```

This includes multiplication by the integer bases.

Let $`V_\lambda\subseteq U_\lambda`$ be the span of the actual coefficient vectors of $A_\lambda$. Let $l$ be the dimension of the span of all scalar functions

```math
f_{\lambda,i,j}(z)=e^{\lambda z} A_{\lambda,i,j}(z).
```

Here $`(i,j)`$ denotes the endpoint monomial index. Distinct frequencies are independent over polynomials, so

```math
l=\sum_\lambda\dim V_\lambda,\qquad
\dim\mathop{\mathrm{span}}\{F_{h,k}\}
=\dim\sum_\lambda C_\lambda V_\lambda\ge l/\rho.
```

For the second equality, a constant linear form on the target kills $F$ precisely when it kills all coefficient vectors at every frequency, that is, the image sum. The inequality is the defining maximality of $\rho$. This is why we optimized over subspaces before constructing the polynomials.

Apply estimate 2 to a basis chosen from the $f_{\lambda,i,j}$. Its Wronskian has order at $m$ at most

```math
ln-(l/\rho)(u-l+1)
\le l\eta n+l^2/\rho
\le n/8+O(D^6).
```

Since $`l=O(D^3)`$, derivatives through $n$ at $m$ separate the whole span. No assertion that the original columns are independent is needed.

## 6. Integer pairings

For each $`0\le v\le n`$ form the integer

```math
I_v=n!\sum_{\lambda,i,j}p^i q^j
       (\partial+\lambda)^v A_{\lambda,i,j}(m).
```

Substituting Section 4 and using $`e^{\lambda m}=t^\lambda`$ gives

```math
I_v=n!\sum_{h,k}w^h t^k F_{h,k}^{(v)}(m)
          + O(b^{-3D/4+o(1)}).
```

Indeed the shift $`t^{-\lambda}`$ in the expansion is exactly canceled when the exponential is differentiated. The factor $`t^\lambda`$ on the error is at most $`e^{Dm}=b^{o(1)}`$. The remaining multiplier is bounded by $`n!\exp(H_1+m)(D+1)^n`$. This is at most $`b^{D/4+o(1)}`$, using $`\log n\le L`$ and $`H_1+n\log(D+1)+m=o(B)`$. There are only polynomially many indices in $D$.

By $`\rho\ge D/30`$, we have $`u-v\gg Dn`$ uniformly. In estimate 3 with $R=D$, the negative log contribution is at least a positive constant times

```math
DnL^\theta,\qquad
\frac{DnL^\theta}{DB}\longrightarrow\infty,
```

since $`\log((u-v)/(e(D+1)m))\ge L^\theta-O(\log L)`$. The remaining log costs are $O(DB)$, including $n!$, the matrix heights, the number of entries and the factors $`w^h t^k`$. Thus $`|I_v|\lt1`$ for every such $v$ for large $b$, and all these integers vanish.

It follows that the function

```math
\sum_{\lambda,i,j}t^{-\lambda}p^i q^j f_{\lambda,i,j}(z)
```

has derivatives zero through order $n$ at $m$. By Section 5 it vanishes identically. Independence across frequencies implies $`\sum_{i,j} p^i q^j A_{\lambda,i,j}(z)=0`$ for every $\lambda$. Take a nonzero coefficient vector of one $A_\lambda$ in the divided-power basis. It gives a nonzero integer polynomial of degree at most $D$ and coefficient log size at most $H_1$ vanishing at $`(p,q)`$. This contradicts Section 2 with a sufficiently large fixed $C$. The theorem follows.
