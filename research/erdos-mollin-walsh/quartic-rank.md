# Computing the surface rank on a quartic elliptic curve

**Partial theorem for Erdős #364.** For $t^3-t=As^6$ let $B_A$ be the abelian surface in the [center uniqueness theorem](abelian-surface-slope.md). Put $H=\mathbb Q(\alpha)$ with $\alpha=\sqrt{2\sqrt3-3}$, and $b=\alpha^3A$. Then

```math
2\,\mathop{\mathrm{rank}}B_A(\mathbb Q)
=\mathop{\mathrm{rank}}\mathcal E(H),\qquad
\mathcal E:Y^2=X^3-b.
```

There is also a single degree-three isogeny descent whose rational quotient has dimension exactly $`\mathop{\mathrm{rank}}B_A(\mathbb Q)`$. Every positive center divisible by four supplies an explicit **nonzero** element of that quotient. For $A=60$ a certified number-field computation gives surface rank one, so the only nonzero rational $t$ with $v_2(t)>0$ on $t^3-t=60s^6$ is $4$, with $s=\pm1$. The general problem requires controlling $A$ as it varies.

## The quartic field and its conjugate isogeny

Let $\lambda$ be the involution of $H/\mathbb Q(\sqrt3)$ switching $\alpha$ and $-\alpha$. The two maps in the [sextic-cover proof](sextic-cover.md), in coordinates over $H$, have targets $\mathcal E$ and its conjugate $\mathcal E^+:Y^2=X^3+b$. They are

```math
f(t,s)=\left((1+\alpha t)/s^2,(1+\sqrt3\alpha t)/s^3\right),
\qquad \lambda f(t,s).
```

The degree-three map $\phi:\mathcal E^+\to\mathcal E$ is the usual Mordell isogeny followed by scaling with $\sqrt3$:

```math
\phi(X,Y)=\left(\frac{X^3+4b}{3X^2},
\frac{Y(X^3-8b)}{3\sqrt3 X^3}\right).
```

The isogeny with $b$ replaced by $-b$ goes in the other direction. Both multiply the invariant differential on pullback by $\sqrt3$, so their composition is $[3]$ in characteristic zero. The two homomorphisms $f$ and $\phi\lambda f$ from $B_{A,H}$ to $\mathcal E$ are independent; before composing with $\phi$ their differential independence was proved in the sextic-cover calculation. By Weil restriction they give two independent rational homomorphisms $`B_A\to\mathop{\mathrm{Res}}_{H/\mathbb Q}\mathcal E`$. The [rational simplicity and endomorphism algebra](abelian-surface-slope.md) now give multiplicity at least two. Both sides have total dimension four, proving the rational isogeny with $B_A^2$ and the rank identity.

On $\mathcal E(H)$ the endomorphism of abelian groups $J=\phi\circ\lambda$ has $J^2=[3]$. Neither $\mathcal E$ nor $\mathcal E^+$ has a nonidentity rational point in the kernel of its isogeny, since $b$ and $-b$ have negative norm from $H$ to $\mathbb Q(\sqrt3)$ at the chosen real embedding and are therefore nonsquares. In particular $\mathcal E(H)$ has no three-torsion. On torsion $J$ is thus bijective. If the free rank is $2d$, the absolute determinant of $J$ on the free lattice is $3^d$. This proves

```math
\dim_{\mathbb F_3}\mathcal E(H)/\phi\mathcal E^+(H)=d=\mathop{\mathrm{rank}} B_A(\mathbb Q).
```

For a center $n$, the point $P=f(n,s)$ is outside the isogeny image. In fact at an image point the ordinate plus $\sqrt{-b}$ is a cube over $H(\sqrt{-b})$, by the identity

```math
\left(\frac{Y+\sqrt{-3b}}{\sqrt3 X}\right)^3
=\frac{Y(X^3-8b)}{3\sqrt3 X^3}+\sqrt{-b},\qquad Y^2=X^3+b.
```

Multiplying the candidate ordinate plus $\sqrt{-b}$ by $s^3$ gives exactly the noncube $1+\sqrt3\alpha n+\sqrt{-\alpha^3(n^3-n)}$ from the [cyclic cubic extension](explicit-cubic-ray.md), with a consistent choice of sign. The map is evaluated away from its kernel for a finite nontorsion image. This gives the claimed nonzero class.

## An unconditional computation for the full twist with $A=60$

The example $n=4$, $s=1$ and the two independent conjugate maps give rank at least two on the quartic elliptic curve. Indeed the two image points are independent: under the identification with $M_A$ over the splitting field they are the two independent images of the center in the sextic-cover proof, with an isogeny on the second factor (a nonzero complex multiplication scalar under this identification).

I computed the upper bound by Denis Simon's number-field two-descent in PARI/GP 2.19.1. The elliptic curve has no rational two-torsion because $60$ is a noncube over a quartic field. The returned **second** component was two, the dimension of the two-Selmer group. This is the upper bound used here. The lower bound above is independent of any parity inference about the Tate–Shafarevich group printed by the software. The base quartic and the degree-twelve descent field both passed unconditional `bnfcertify`. Their discriminants were $-1728$ and $-38561046047539200000000$ and the latter class group was cyclic of order three. [Simon's descent algorithm](https://www.cambridge.org/core/journals/lms-journal-of-computation-and-mathematics/article/computing-the-rank-of-elliptic-curves-over-number-fields/8FAFF26D93D01A154C51CF897E4BE6CD) · [Pinned script directory](https://github.com/sagemath/sage/tree/450863b03e14c23944afb1b8b5ed35512bb43d07/src/sage/ext_data/pari/simon)

Run the following in that script directory. Setting the large-prime threshold to zero uses the exhaustive local test. The final zero argument avoids auxiliary norm-field class groups for solving conics. The degree-twelve relative-to-absolute conversion used translation parameter zero.

```gp
default(parisizemax,1500000000);
read("ellcommon.gp"); read("qfsolve.gp"); read("ell.gp");
default_ell(2,1,1,1,20,0); setrand(26);
B=bnfinit(y^4+6*y^2-3,1); a=Mod(y,B.pol); h=(a^2+3)/2;
b=60*a^3; T=rnfequation(B,x^3-b,1);
if(T[3]!=0 || !bnfcertify(B) || !bnfcertify(bnfinit(T[1],1)),error("certificate"));
P=[1+4*a,1+4*h]; X=1-4*a; Y=1-4*h;
Q=[(X^3+4*b)/(3*X^2),Y*(X^3-8*b)/(3*h*X^3)];
E=ellinit([0,0,0,0,-b],B);
if(!ellisoncurve(E,P)||!ellisoncurve(E,Q),error("point"));
R=bnfellrank(B,[0,0,0,0,-b],[P,Q],1,0);
print(R[2]);
```

This gives quartic rank exactly two and surface rank one. The 2-adic uniqueness theorem applies to all rational points on this fixed twist with $v_2(t)>0$. Since $t=4$ occurs and $5$ has a simple prime factor, the twist contributes no powerful triple.
