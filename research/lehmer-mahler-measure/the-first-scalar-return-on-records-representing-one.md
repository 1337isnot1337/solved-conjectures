# The first scalar self-return on quaternion records representing one

In the even-degree, finite-split Salem model, the identity-chart centered period row is $b_1(i)=r_i(1)-1/M$ on the principal binary slice. Here $r_i(1)$ counts the norm-one vectors of the quaternion lattice, $M=D^{3/2}\zeta_F(2)/(4\pi^2)^d$, and $\pi$ is proper quaternion probability. Most of the squared norm of this row is carried by the rare records with $r_i(1)>0$. The following threshold is computed in the binary field alone. It gives a physical upper radius on **every** one of those records and, through a fixed degree-exponential factor times $\sqrt D$, an attainable matching radius on almost all of their squared period mass. Throughout $E/F$ is the Salem extension, $d=[F:\mathbb Q]$, $`D=|\mathrm{disc}\,F|`$, and the Salem number is bounded by $B$. The asymptotic statements assume $d,D^{1/d}\to\infty$. [The centered identity row and its actual inverse cost](absolute-cost-of-the-degree-one-brandt-projectors.md).

## A self-return detected without enumerating quaternion orders

Let $H_{\rm sc}$ be the least primary value of $1+2k$, over the following arithmetic data:

* $k\in O_F$ with $k_0>0$ and $-1<k_\sigma<0$ at all compact places.
* $a\in O_E$ with $N_{E/F}(a)=-k(k+1)$.
* For $A_+=(a)+(k+1)O_E$, the norm-one ideal $A_+/\bar A_+$ is principal with a generator of relative norm one.

This minimum is the first distance cosine of a scalar perpendicular between principal binary axes at any record representing one. Such a scalar perpendicular always returns to the same geometric record. Here scalar means that the quaternion projection of the incoming binary plane lands in the scalar line after identifying the target lattice with a maximal order. To make this identification, choose a norm-one vector $e$ of its lattice $M_i$. Then $M_i=eR_i$ for its right order and $e^{-1}M_i=R_i$ by a proper rational isometry. The first scalar height is the same for every possible choice. [Normalization of unit-representing lattices](ordinary-counts-and-stabilizers-of-quaternion-records.md). [All incoming coplanar planes CR1–CR5](counting-coplanar-returns-from-every-binary-label.md).

Indeed a nonzero rank-one projection gives a coplanar perpendicular. In the coordinates of (CR3), write $n$ for its timelike line generator, $s=N(n)$, $\mathfrak b=(O_E/n)\cap F$, and $z=2s t$ for the scalar quaternion coordinate. The lattice condition is $t\in\mathfrak b$, since a maximal order intersects its center in $O_F$. The norm equation becomes $s t^2=-k(k+1)$, so $a=tn\in O_E$ has the stated norm. Conversely take $n=a$ and $t=1$, reversing the sign of $a$ if necessary to choose the future generator. Its scalar content contains $O_F$, so the primitive norm ideal $(s)\mathfrak b^2$ divides $(k(k+1))$. Formula (CR3) now gives the actual integral plane. At a split prime dividing $k+1$ its source ideal has the exponents of $(a/\bar a)$, and away from these primes it is $O_E$ locally. At a nonsplit prime the quotient of a local ideal by its conjugate is trivial. Since $(k)$ and $(k+1)$ are coprime, $A_+$ keeps exactly the part of $(a)$ above $(k+1)$, including all its valuations there. This identifies the incoming binary class. Under the canonical boost, the complementary lattice is $R_i$ locally away from $k+1$ and is the reflection of $R_i$ in the scalar $t$ at the remaining places. That reflection acts by $x\mapsto-\bar x$ and preserves every order. The global complementary lattice is therefore $R_i$ again. This proves the self-return assertion with the actual full-level lattice, including the dyadic primes. [Local complementary-lattice computation JS2](binary-and-spinor-labels-of-coplanar-salem-returns.md#the-spinor-shift-of-an-individual-arc).

There is at least one such return. For every $m>0$ with $\lambda^{2m}\equiv1\pmod{2O_E}$ the two integral norm-one reflections of (ER1) move the axis through the subspace $E\oplus F1$ and give an actual principal self-return. Thus $H_{\rm sc}\le\cosh(2m\log\lambda)$. For a bounded height the set of $k$ is finite. Multiplication of $a$ by powers of the relative unit balances its two primary absolute values and leaves the norm and $A_+$ unchanged. It then bounds every archimedean coordinate, so the minimum can be found by finite enumeration. [The explicit integral reflections ER1](explicit-returns-of-the-principal-salem-axis.md#the-integral-isometry).

## Short nonscalar contacts on the actual centered row

For $1\le H\le\sqrt D$, the fraction of the squared mass $\pi_i|b_1(i)|^2$ on unit-representing records that can have a nonscalar incoming arc of distance cosine at most $H$ from any principal binary record is at most

```math
                         C_B^d H^2/D.                                 \tag{SR1}
```

To see this, choose the normalization $e^{-1}M_i=R_i$. For the incoming plane use its integral principal binary parametrization by $O_E$. Two consecutive powers of the primitive relative unit bracket the parameter zero on the spacelike unit hyperbola at the perpendicular foot. Their quaternion projections belong to $R_i$. Each has reduced norm at most $1+H^2\sinh^2 L$ at the primary place and at most one at the compact places, by (GC2), where $L$ is the primitive period. The powers are an $F$-basis. If the projection of the plane is not scalar, at least one projected vector $z$ is noncentral. Then $v=z-\bar z$ is nonzero integral of trace zero and

```math
 \xi=N_B(v)\gg0,\qquad
 \xi_0\le 4(1+H^2\sinh^2 L),\qquad \xi_\sigma\le4\quad(\sigma\ne0).
                                                                         \tag{SR2}
```

This uses the Euclidean quaternion norm at each real embedding and $\bar z=\mathrm{Trd}(z)-z\in R_i$. The same bound holds when different choices of the unit $e$ give different scalar lines. For example, a nonscalar contact for any one such choice already supplies an obstruction of form (SR2). [Two bracketing powers and their norms GC2](geometric-collars-on-the-principal-binary-packet.md#projecting-spacelike-units-onto-the-other-quaternion-lattice).

The integral ideal-box bound (GI1) gives at most $C_B^d H$ possible elements $\xi$ in (SR2). Indeed its volume parameter is at most $C_B^d H^2$; the possible large-volume term is at most $C_B^d H^2/\sqrt D\le C_B^d H$. If $R_i$ represents such a $v$ then $(e,ev)$ in $M_i$ is a pair with norms $(1,\xi)$ and polar entry zero. Its Gram discriminant ideal is $(4\xi)$ with norm at most $C_B^dH^2$. For sufficiently large fields this norm is bounded by a fixed power of $D$. At each fixed $\xi$ the proper mean of its independent pair count is at most $C_B^d D^{-5/2}H$ by (DCQ2). A union bound gives proper probability at most $C_B^dD^{-5/2}H^2$ of even one such obstruction. This calculation takes the mean at fixed trace zero before summing norms. [Ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Fixed-trace quaternion pair mean DCQ2](centered-quaternion-coefficients-across-diagonal-cusps.md#quaternion-pairs-with-two-fractional-ideals).

The full squared norm of this particular centered row is

```math
 \mathbb E_\pi |b_1|^2=2/M+O_B(C_B^dD^{-5/2}+M^{-2}).                \tag{SR3}
```

For the second moment of $r_i(1)$ each vector has exactly two dependent partners, itself and its negative. An independent pair has integral polar entry in the box of radii two at every embedding. There are $C^d$ possibilities by (GI1), and (DCQ2) gives $C_B^dD^{-5/2}$ for their total mean. Now use $\mathbb E_\pi r_i(1)=1/M$. The inactive records together contribute at most $M^{-2}$ to (SR3). On active records $r_i(1)=|R_i^1|\le2\max(60,16d^2)$, so conversion of the exceptional proper probability to its fraction of the active squared mass incurs at most $C_B^d M$. This proves (SR1). [Order stabilizers and the exact first moment QRC1–QRC4](ordinary-counts-and-stabilizers-of-quaternion-records.md).

## Optimizing this witness rather than its pointwise maximum

Take $`H_*=a_B^{-d}\sqrt D`$ with fixed $a_B>1$ sufficiently large to make (SR1) at most $2^{-d}$ there, and set $`H=\min(H_{\rm sc},H_*)`$. Keep each active principal record without an obstruction (SR2) at radius $s(H)=\tfrac12\mathrm{arcosh} H$. Among these records every nonscalar contact through $H$ is excluded and every scalar contact has height at least $H_{\rm sc}$. Hence their open tubes are disjoint, including self-translates. The selection can be taken invariant under reversal: $eR_i$ and its conjugate give conjugate orders after normalization, preserving the trace-zero norms. Take zero radii elsewhere, or keep the large tubes from (DO10) as well. Those records have no incoming arc from anywhere through $a'_B{}^{-d}D^{3/5}$, which exceeds $`H_*`$ eventually. Give a record in both selections the larger radius. The union of these tubes is still admissible. [One simultaneous ordinary spectral band DO10](period-eigenvalues-on-simultaneous-collars-and-determinant-orbits.md#retaining-the-mean-spectrum-on-one-admissible-assignment).

For all sufficiently large fields, with the supremum taken over admissible assignments, these facts give

```math
 (1-o_B(1))A_5(s(H))\le
 \sup_W\frac{\mathbb E_\pi W|b_1|^2}{\mathbb E_\pi|b_1|^2}
 \le A_5(s(H_{\rm sc}))+D^{-1/6+o_B(1)}.                             \tag{SR4}
```

The upper bound follows since each active record has its own scalar self-return at height $H_{\rm sc}$. Inactive records contribute at most $M^{-2}\mathbb E_\pi W$. The principal collar moment gives $\mathbb E_\pi W\le D^{4/3+o_B(1)}$, and division by (SR3) gives the stated additive error. If $`H_{\rm sc}\le H_*`$, the supremum in (SR4) is $(1+o_B(1))A_5(s(H_{\rm sc}))$. Indeed (IPR2) gives $H_{\rm sc}\ge2^d$, so this tube factor is bounded away from zero. [Critical-volume moment CV1](critical-volume-moment-of-principal-collars.md). [Uniform lift separation IPR2](integral-binary-coefficients-and-coplanar-axis-counts.md).

For the original centered principal synthesis $S_1$ this is an absolute lower bound once the output is normalized. The physical identity-chart construction gives an output $g$ with $`S_1^*g=b_1`$ and $`\|g\|^2\le C_B^d LD^2`$. Testing $`g/\|g\|`$ on the constructed assignment gives

```math
 \|S_1D_WS_1^*\|\ge
       \frac{c_B^d}{LD^2M}\min(H_{\rm sc},\sqrt D).                   \tag{SR5}
```

Here $A_5(s(H))\asymp H$ at large $H$, and the factor $a_B^{-d}$ is absorbed in $c_B^d$. In particular if $H_{\rm sc}\ge a_B^{-d}\sqrt D$ this gives $c_B^d D^{-3}$ after using the mass formula and $L\le\log B$. A lower bound of this size for the tested row in all fields would need additional information on its scalar return or its inverse cost. The optimized gain in (SR4) is a relative statement about a specified physical vector. Its scale differs from the norm of the entire centered Gram, and the attainable lower bound for the full Salem gap remains open. [Identity-chart inverse cost and the upper obstruction BI10](absolute-cost-of-the-degree-one-brandt-projectors.md).

## The incoming class changes the first height in a quartic packet

Take $F=\mathbb Q(\phi)$ with $\phi=(1+\sqrt5)/2$, $\lambda+\lambda^{-1}=5+8\phi$, and $E=\mathbb Q(\lambda)$. Here $\mathrm{Cl}(E)\simeq C_E\simeq\mathbb Z/3$ under the map $\theta(A)=[A/\bar A]$. In this field the first scalar height without a restriction on the incoming binary label is $7+12\phi$. Requiring a principal incoming class gives instead

```math
                         H_{\rm sc}=67+110\phi.                        \tag{SR6}
```

The tests can be reproduced by the finite calculation below. Write $K=33+55\phi$, $t=5+8\phi$, and $\Delta=t^2-4$. Normalize $a$ by powers of $\lambda$ and a sign so that its relative trace $s$ has primary coordinate in $[0,5(k_0+1)]$. Indeed the balanced trace is at most $2\sinh((\log\lambda)/2)\sqrt{k_0(k_0+1)}$, and $\sqrt{t_0-2}<5$. At the compact place $|s'|\le2\sqrt{-k'(k'+1)}\le1$. For a given pair $(k,s)$ the roots of $X^2-sX-k(k+1)$ belong to $E$ when $(s^2+4k(k+1))/\Delta$ is a square in $F$; its square root $v$ gives $a=(s+(2\lambda-t)v)/2$. The square discriminant in $F$ itself cannot give another case: a root in $F$ has nonnegative primary relative norm. The polynomial is monic integral. Choosing the opposite square root conjugates $A_+$, preserving the test $\theta(A_+)=1$. [Field and ideal-class computations](both-binary-endpoints-of-a-coplanar-salem-return.md#a-cubic-binary-class-group).

There are 55 possible $k$ through $K$ and 552 possible $s$ in the single larger box $0\le s_0\le5(K_0+1)$, $|s'|\le1$. The square test with the individual trace bound gives the following table. The nonzero class coordinates can be negated by changing the choice of square root or class-group generator.

| $k$ | $s$ | $v$ | $[A_+]=0$ |
| --- | --- | --- | --- |
| $3+6\phi$ | $11+17\phi$ | $-1-\phi$ | no |
| $6+10\phi$ | $3+5\phi$ | $-1-\phi$ | no |
| $9+16\phi$ | $7+12\phi$ | $-1-2\phi$ | no |
| $14+24\phi$ | $16+27\phi$ | $-2-3\phi$ | no |
| $28+46\phi$ | $67+110\phi$ | $-5-8\phi$ | no |
| $33+55\phi$ | $57+92\phi$ | $-5-8\phi$ | yes |

For an exact enumeration in PARI/GP, use the following code. In the integer loops an element $u=a+b\phi$ satisfies $b=(u_0-u')/\sqrt5$ and $a=u'-b\phi'$. The loop rectangles therefore include both entire boxes. The exact archimedean sign tests decide their boundaries.

```gp
F = bnfinit(y^2-y-1, 1);
E = bnfinit(x^4-18*x^3+3*x^2-18*x+1, 1);
if (bnfcertify(F)*bnfcertify(E)!=1 || F.no!=1 || E.cyc!=[3], error("classes"));
ph = Mod(y,F.pol); t = 5+8*ph; delta = t^2-4;
la = Mod(x,E.pol); imagePhi = (la+la^-1-5)/8;
inE(z) = subst(lift(z),y,imagePhi);
sg(z,i) = if(z==0,0,nfeltsign(F,z)[i]);
kmax = 55*ph+33; ks = List(); ss = List(); rows = List();
{for(b=0,60, for(a=-2,65, my(k=a+b*ph);
  if(sg(k,2)>0 && sg(k+1,1)>0 && sg(k,1)<0 && sg(kmax-k,2)>=0,
     listput(ks,k))));}
{for(b=-2,285, for(a=-3,182, my(s=a+b*ph);
  if(sg(s,2)>=0 && sg(1-s,1)>=0 && sg(1+s,1)>=0 && sg(5*(kmax+1)-s,2)>=0,
     listput(ss,s))));}
{for(i=1,#ks, my(k=ks[i]); for(j=1,#ss, my(s=ss[j]);
  if(sg(5*(k+1)-s,2)<0,next);
  my(rad=(s^2+4*k*(k+1))/delta);
  if(!issquare(norm(rad)),next);
  my(roots=nfroots(F,x^2-rad)); if(!#roots,next);
  my(a=(inE(s)+(la-la^-1)*inE(roots[1]))/2);
  my(ap=idealadd(E,a,inE(k+1)));
  listput(rows,[lift(k),lift(s),lift(roots[1]),bnfisprincipal(E,ap,0)[1]%3]);
));}
print([#ks,#ss,#rows]); print(Vec(rows));
```
