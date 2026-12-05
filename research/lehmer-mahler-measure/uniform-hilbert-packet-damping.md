# Uniform damping of all characters in the odd Hilbert packet

This continuation combines the [actual RN character family](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound), the [principal Hilbert norm from Hecke separation](odd-hilbert-packet-orthogonality.md#4-the-principal-probability-norm-with-one-inverse-period), and the [LF near-one convexity argument](relative-lvalue-damping.md#4-a-near-one-convexity-bound-retaining-the-field-euler-product). It bounds the entire character average uniformly in the field and packet at a fixed Salem Mahler ceiling. The diagonal restriction and other reciprocal signatures remain separate.

## 1. Exact conductor and archimedean data

Let $`E/F`$ be the Salem extension, $`[F:\mathbb Q]=d`$, and use the characters
$`\mu_\nu=(\chi\nu)\circ(y\mapsto y/\iota y)`$ from RN1. They are nontrivial finite-order Hecke characters, with primitive finite conductor

```math
\mathfrak f_\nu\mid4O_E,\qquad
Q_\nu:=D_E N_E\mathfrak f_\nu\le D_E16^d.
\tag{UL1}
```

RN proves the conductor assertion for every old wide-packet character $`\nu`$, including all ramified places. At the two real places of $`E`$ the character is sign; at each of its $`d-1`$ complex places it is trivial. A finite-order continuous character of $`\mathbb C^\times`$ is trivial. Thus the completion, with $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`$, is

```math
\Lambda(s,\mu_\nu)
=Q_\nu^{s/2}
 \Gamma_{\mathbb R}(s)^{d-1}
 \Gamma_{\mathbb R}(s+1)^{d+1}
 L_{E,\mathrm{fin}}(s,\mu_\nu).
\tag{UL2}
```

Here $`\Gamma_{\mathbb C}(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)`$. In particular the gamma-factor count is $`2d`$, not $`d`$. The completed function is entire of order one and satisfies the functional equation with $`\overline{\mu_\nu}`$ and a root number of modulus one.

The general-number-field convention, conductor $`D_KN_K\mathfrak f_\chi`$, real-gamma exponent sum $`[K:\mathbb Q]`$, entire order and functional equation are stated in Thorner–Zaman, *An explicit bound for the least prime ideal in the Chebotarev density theorem*, Algebra & Number Theory 11 (2017), Section 2B, printed p. 1141, equations (2-3)–(2-6). Those actual passages, including the general-field notation on p. 1140, were reopened in the [primary PDF](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-p.pdf). Only these standard Hecke-function facts are used, not a least-prime estimate or a zero-free region.

## 2. The character-uniform bound at one

Fix $`0<\epsilon\le1/4`$ and put
$`Z_E=\zeta_E(1+\epsilon)`$ and $`\theta=\epsilon/(1+2\epsilon)`$.
The [beta-integral proof of LF9](relative-lvalue-damping.md#4-a-near-one-convexity-bound-retaining-the-field-euler-product) applies to each real-gamma factor, of either parity:

```math
\left|
\frac{\Gamma_{\mathbb R}(1+\epsilon-it+a)}
     {\Gamma_{\mathbb R}(-\epsilon+it+a)}
\right|\le16(1+|t|),\qquad a\in\{0,1\}.
\tag{UL3}
```

The right Euler boundary is at most $`Z_E`$. The functional equation and UL3 bound the left boundary by
$`Z_E Q_\nu^{1/2+\epsilon}[16(1+|t|)]^{2d}`$.
Apply the three-lines argument of LF10 to
$`L_{E,\mathrm{fin}}(s,\mu_\nu)/(s+2)^{2d}`$ in the strip
$`-\epsilon\le\mathop{\mathrm{Re}}s\le1+\epsilon`$. Its boundary bounds are respectively
$`Z_EQ_\nu^{1/2+\epsilon}(16\sqrt2)^{2d}`$ and
$`Z_E/(3+\epsilon)^{2d}`$.
The same finite-order growth argument used in LF justifies the unbounded strip. At $`s=1`$ the left interpolation weight is $`\theta`$. Consequently

```math
\begin{aligned}
|L_{E,\mathrm{fin}}(1,\mu_\nu)|
&\le Z_EQ_\nu^{\epsilon/2}
 (16\sqrt2)^{2d\theta}
 \frac{3^{2d}}{(3+\epsilon)^{2d(1-\theta)}}
\\ &\le Z_EQ_\nu^{\epsilon/2}
 (48\sqrt2)^{2d\epsilon/(1+2\epsilon)}.
\end{aligned}
\tag{UL4}
```

This proof keeps the field Euler product; it does not replace it by a fixed rational zeta value raised to the degree.

For any quadratic extension and any real $`s>1`$,
$`\zeta_E(s)\le\zeta_F(s)^2`$, term by term over the primes of $`F`$. A split prime gives equality, an inert prime contributes $`(1-q^{-2s})^{-1}\le(1-q^{-s})^{-2}`$, and a ramified prime contributes $`(1-q^{-s})^{-1}`$. Define

```math
K_\epsilon
=4^\epsilon(48\sqrt2)^{2\epsilon/(1+2\epsilon)}.
\tag{UL5}
```

Using UL1 in UL4 gives, simultaneously for every packet character,

```math
0<
\frac{L_{E,\mathrm{fin}}(1,\mu_\nu)}{\sqrt{D_E}}
\le
\zeta_F(1+\epsilon)^2
 K_\epsilon^dD_E^{-(1-\epsilon)/2}.
\tag{UL6}
```

Positivity is the already checked RN positivity; the absolute-value proof would also suffice. The same upper bound holds for the maximum over $`\nu`$ and hence for its probability average. All constants are independent of $`\nu`$, the class number and its order.

## 3. Damping of the actual principal Hilbert norm

Write $`L=L_*`$ for the primitive positive period, $`h=h_T`$, and $`s_2`$ for the number of primes of $`F`$ above two. HO12, with its actual finite vector, probability measure and leading coefficient $`2/L`$ unchanged, now gives

```math
\|H_1\|_{\rm Hilb,prob}^2
\le
\frac{2^{s_2+2-d}}{\pi L\,\zeta_{F,\mathrm{fin}}(2)}
\zeta_F(1+\epsilon)^2
K_\epsilon^dD_E^{-(1-\epsilon)/2}.
\tag{UL7}
```

The discriminant tower gives $`D_E\ge D_F^2`$. The previously source-checked [unconditional Odlyzko bound in LF12](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping) is $`D_F\ge58.6^d e^{-70}`$. Therefore

```math
\boxed{\quad
\|H_1\|_{\rm Hilb,prob}^2
\le
\frac{2^{s_2+2}e^{70(1-\epsilon)}}{\pi L\,\zeta_{F,\mathrm{fin}}(2)}
\zeta_F(1+\epsilon)^2
\left(\frac{K_\epsilon}{2\cdot58.6^{1-\epsilon}}\right)^d.
\quad}
\tag{UL8}
```

Fix a Mahler ceiling $`B>1`$. The [Euler-product bound LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth) gives
$`\log\zeta_F(1+\epsilon)=o_{B,\epsilon}(d)`$ uniformly over the Salem fields under consideration. Also $`s_2=o_B(d)`$ by the exact finite-residue-degree and tail argument recorded after RN23: for each fixed cutoff $`f_0`$ use LF6 for $`f\le f_0`$, while the remaining number of primes is at most $`d/(f_0+1)`$.
Since $`\zeta_F(2)\ge1`$, take the uniform degree limsup in UL8, and then let $`\epsilon\downarrow0`$. This yields

```math
\limsup_{d\to\infty}
\ \sup_{\substack{\alpha\ {\rm Salem},\ [\mathbb Q(\alpha):\mathbb Q]=2d
                  \\ \alpha\le B}}
\left(L_*\|H_1\|_{\rm Hilb,prob}^2\right)^{1/d}
\le\frac1{117.2}.
\tag{UL9}
```

An empty degree family imposes no condition. Equivalently, for every $`c>1/117.2`$ there is a constant $`C_{B,c}`$, independent of the field and degree, such that
$`\|H_1\|_{\rm Hilb,prob}^2\le C_{B,c}c^d/L_*`$.
For the finitely many low degrees left by the uniform limsup, UL7 with a fixed $`\epsilon`$, $`D_E\ge1`$, $`s_2\le d`$ and $`\zeta_F(1+\epsilon)\le\zeta(1+\epsilon)^d`$ gives a field-independent bound. No finiteness theorem for the low-degree family is needed for this last step.

The Hilbert norm is the probability norm on the actual level. Its diagonal restriction is the original principal weight-$`d`$ modular cusp form with first coefficient $`2/L_*`$; this is an exact identity of functions, not an inequality of norms. UL8–UL9 do not bound the diagonal coefficient functional, the scalar Petersson norm, or its finite-level index. The current source and the Hilbert norm comparison use the Salem signature; the elementary general-field estimate UL4 does not supply an analogous torus source in other reciprocal signatures.

The coordinating and three-flow researchers independently read the complete UL1–UL9 proof, reopened the saved LF/RN/HO dependencies, and read the actual Thorner–Zaman passages cited above. Both passed the full mathematical and source audit, including the gamma count, conductor and Euler factors, uniformity in the packet character and low-degree completion. The coordinating researcher also read the complete saved proof and both navigation changes and passed the final saved-file review. No numerical test or Lean verification is claimed.
