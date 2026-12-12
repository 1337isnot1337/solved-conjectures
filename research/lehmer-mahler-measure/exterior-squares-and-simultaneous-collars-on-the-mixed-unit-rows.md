# Exterior squares and simultaneous collars on the mixed unit rows

Let $E/F$ be a Salem extension with even trace degree $d$, field discriminant $D=|D_F|$ and bounded Salem measure $B$. Take the totally definite quaternion algebra split at all finite places. Let $\beta$ be the positive primitive relative unit of period $L$, let $h$ be the binary class number, and let $M=D^{3/2}\zeta_F(2)/(4\pi^2)^d$ be the quaternion mass parameter. We use proper quaternion probability $\pi$ and uniform binary probability. Asymptotic statements assume $d,D^{1/d}\to\infty$. Write $H_{\rm sc}$ for the first scalar principal-to-principal return at a quaternion order, computed in the binary field by [the scalar norm and ideal-class test](the-first-scalar-return-on-records-representing-one.md).

Let $\Sigma_E$ consist of the totally positive norm squareclasses from $E$ with even valuations everywhere finite. For $\nu\in\Sigma_E$ choose $x_\nu\in E$ of norm $\nu$ and the fractional base ideal $\mathfrak t_\nu$ with $\mathfrak t_\nu^2(\nu)=O_F$. Write $a_\nu$ for the class of $\mathfrak t_\nu x_\nu O_E$. The mixed physical row is $`v_\nu(a,i)=\sqrt h\,\mathbf1_{a=a_\nu}(r_\nu(i)-1/M)`$, where $r_\nu$ counts vectors of norm $\nu$ in $\mathfrak t_\nu^{-1}M_i$. Put $`S_c=\sqrt{hL}\,\mathcal T P_c`$ for the unsmoothed centered joint synthesis and $W=A_5(s)$ for the physical tube factor. There is one assignment of disjoint open tubes with

```math
 \lambda_{|\Sigma_E|}(S_c D_W S_c^*)
 \ \ge\ \frac{c_B^d}{LD^2M}\min\{H_{\rm sc},\sqrt D/\sinh L\}.       \tag{ES1}
```

The same collar scale was known for one principal row. Here every nonscalar short contact at an active target implies a single small quaternion-vector condition, regardless of the incoming binary ideal. A scalar contact between distinct active rows forces two different degree-one squareclasses to be represented at the same target. [Single-row threshold TQ2–TQ6](trace-zero-minima-on-the-centered-identity-row.md). [Mixed rows and their simultaneous physical inverse bound BI6–BI7](absolute-cost-of-the-degree-one-brandt-projectors.md#how-many-simultaneous-directions-occur).

## Detecting nonscalar contacts from every binary ideal

First normalize the target lattice to $O_E\perp R$, where $R$ is a maximal quaternion order. Let $f$ be an incoming isometric binary embedding on an ideal $I$ of relative norm one. Its rational extension is defined on $E$. The exterior square below is over $O_F$ inside the exterior square over $F$. At each finite prime $I$ has a generator of local relative norm one, by the opposite valuations at split primes and zero valuations at all others. The determinant of its multiplication map is one. Therefore

```math
 \bigwedge^2 I=\bigwedge^2 O_E,\qquad
 P_f=f(1)\wedge f(\beta)\in\bigwedge^2(O_E\perp R).               \tag{ES2}
```

This integrality also holds when neither vector on the right is integral on its own. The quaternion and mixed components belong respectively to $\bigwedge^2R$ and $O_E\otimes R$. Apply $u\wedge v\mapsto u\bar v-v\bar u$ to the first component. The result lies in $T_R=(1-\mathrm{conj})R$ since an order is closed under quaternion conjugation. At a real place its length is twice the Euclidean area of the projected parallelogram. In a definite quaternion space it is nonzero whenever the projection has rank two.

Write $\Delta$ for the distance between the axes and $\phi$ for their angle after parallel transport. Choose a unit timelike foot $n$ and spacelike tangent $t$ in the target plane. The corresponding incoming orthonormal frame has the form

```math
 n'=\cosh\Delta\,n+\sinh\Delta\,u,\qquad
 t'=\cos\phi\,t+\sin\phi\,v,                                     \tag{ES3}
```

with $u,v$ orthonormal in the primary quaternion four-space when both are needed. The primary exterior vector is $`\pm\sinh L\,n'\wedge t'`$, by writing the two unit powers in the incoming foot frame. The compact binary norm is Euclidean, so at every compact place $P_f$ has area at most one. Thus the quaternion component in rank two gives a nonzero vector in $T_R$ of compact lengths at most two and primary length $`2\sinh L\sinh\Delta\,|\sin\phi|`$. [Foot frames and the two unit powers GC2](geometric-collars-on-the-principal-binary-packet.md#projecting-spacelike-units-onto-the-other-quaternion-lattice).

For rank one, $\sin\phi=0$ and the mixed component is $`\pm\sinh L\sinh\Delta\, t\otimes u`$ at the primary place. Choose the sign of $t$ on the spacelike unit branch containing $1$, and a power $\beta^j$ at parameter distance at most $L/2$ from $t$ on that branch. Contract the first tensor factor with the full binary norm polar against $\beta^j$. This integral functional gives an element $b$ of $R$. At the primary place its multiplier on $t$ has modulus between $2$ and $2\cosh(L/2)$. At a compact place the contracted quaternion vector has length at most two. Indeed it is the quaternion projection of contraction of the whole unit-area bivector by a functional of length two. If the quaternion projection line is noncentral, $b-\bar b$ is nonzero. Its compact lengths are at most four. Thus every nonscalar incoming contact of height $\cosh\Delta\le H$, even from an arbitrary binary ideal, forces

```math
 0\ne w\in T_R,\qquad |w_0|\le 4\cosh(L/2)H\sinh L,
 \qquad |w_\sigma|\le4\quad(\sigma\ne0).                           \tag{ES4}
```

All distinct marked lifts in the stated regime have positive distance. Rank-zero projection would identify their binary planes. [Integral separation of distinct lifts](integral-binary-coefficients-and-coplanar-axis-counts.md).

## Transporting a mixed row and recognizing scalar contacts

A target active for $\nu$ has a vector $e\in\mathfrak t_\nu^{-1}M_i$ of norm $\nu$. Then $M_i=\mathfrak t_\nu eR$ with $R$ its right order. Locally the generator of $\mathfrak t_\nu$ times $e$ has unit determinant, hence generates the right lattice. Choose the target binary representative $\mathfrak t_\nu x_\nu O_E$. Divide both lattices by the central ideal $\mathfrak t_\nu$ and then divide their coordinates on the left by $x_\nu,e$, respectively. This carries the target to $O_E\perp R$. On the rational form the coordinate change divides both norms by the same totally positive $\nu$, preserving the projective hyperbolic metric. Polar lattices and rational embeddings transport exactly by this operation and its inverse. An incoming binary ideal $I$ becomes $\mathfrak t_\nu^{-1}x_\nu^{-1}I$, again of relative norm one. In particular (ES4) applies to every incoming label after this normalization. One may choose $x_\nu$ positive at the two primary places by changing its sign.

Suppose the incoming record is active for $\mu$. Its transported binary class is $a_\mu/a_\nu$ and its transported quaternion complement represents $\kappa=\mu/\nu$ with fractional parameter $\mathfrak t_\kappa=\mathfrak t_\mu/\mathfrak t_\nu$. For a scalar contact, the transported incoming complement is isometric to $R$. In the rational coplanar boost coordinates it agrees with $R$ locally off the primes dividing $k+1$, and at the remaining primes it is the reflection of $R$ in a central quaternion. That reflection is $z\mapsto-\bar z$ and preserves $R$. This computation allows arbitrary incoming binary class. Consequently $\mathfrak t_\kappa^{-1}R$ represents $\kappa$. Multiplying its representing vector by $e$ shows $r_\mu(i)>0$ on the **original target**. When $\mu=\nu$, the incoming normalized binary class is principal, so the height of any scalar contact is at least $H_{\rm sc}$. Conversely the principal scalar self-return at exactly that height transports back to each active target. [Local computation of the complementary lattice JS2](binary-and-spinor-labels-of-coplanar-salem-returns.md#the-spinor-shift-of-an-individual-arc). [Scalar self-return and its class condition](the-first-scalar-return-on-records-representing-one.md#a-self-return-detected-without-enumerating-quaternion-orders).

## One assignment and its physical eigenvalues

For each $\nu$ delete active records $i$ that also represent any other $\mu\in\Sigma_E$, and those whose normalized right order admits a vector as in (ES4). The latter condition is independent of the degree-one generator of the same right ideal. For $1\le X\le\sqrt D$, the fraction of the active squared row mass lost to a nonzero trace-zero vector with compact lengths at most four and primary length at most $X$ is at most $C_B^d X^2/D$. Indeed its norm $\xi$ is integral, primary at most $X^2$ and compact at most 16. The ideal-box estimate gives at most $C^d X$ such $\xi$. In $\mathfrak t_\nu^{-1}M_i$ the vectors $e,ew$ have norms $\nu,\nu\xi$ and zero polar entry. Their effective Gram discriminant is $(4\xi)$, since $\mathfrak t_\nu^2(\nu)=O_F$. The proper mean count is at most $C_B^d D^{-5/2}X$ per norm. On an active lattice $r_\nu=|R^1|$ is polynomially bounded in $d$, while $\mathbb E r_\nu^2\ge2/M$ and $M\le C^d D^{3/2}$. These estimates prove the claimed loss for either raw or centered active squared mass. [Quaternion pair estimate DCQ2](centered-quaternion-coefficients-across-diagonal-cusps.md#quaternion-pairs-with-two-fractional-ideals). [Ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Order unit bound QRC1](ordinary-counts-and-stabilizers-of-quaternion-records.md#finite-rotations).

For different squareclasses, the raw mean of $r_\nu r_\mu$ is at most $C_B^dD^{-5/2}$ by the independent-pair computation in BI6. Thus the fractional loss to all simultaneous representations is at most $C_B^d |\Sigma_E|/D=D^{-1/2+o_B(1)}$ or less. Here $|\Sigma_E|\le D^{1/2+o_B(1)}$. Choose $a_B>1$ sufficiently large and put

```math
 H=\min\{H_{\rm sc},a_B^{-d}\sqrt D/\sinh L\},\qquad
 s(H)=\tfrac12\mathrm{arcosh}\,H.                                    \tag{ES5}
```

Using $X=\max(1,4\cosh(L/2)H\sinh L)$ loses at most $O(2^{-d})$ more squared mass in each row. Give the retained records radius $s(H)$ and omit the rest. Conjugation preserves the norm rows, the two-torsion binary labels and the normalized order's trace-zero lengths up to isometry. Indeed reversing $M_i=\mathfrak t_\nu eR$ gives $\overline {M_i}=\mathfrak t_\nu R\bar e$ with normalized order $\bar e^{-1}R\bar e$. Thus reversal preserves the selection. By (ES4) there is no nonscalar contact between retained lifts at distance less than $2s(H)$. A scalar contact between two different retained rows would imply the double representation just deleted. Within one row its height is at least $H_{\rm sc}$. These open tubes are admissible on the actual packet.

On the retained coordinates the raw rows $`\sqrt h\,\mathbf1_{a=a_\nu}r_\nu`$ have pairwise disjoint supports, even when two binary classes coincide. Each retained squared norm is at least $(2-o_B(1))/M$. The map from row coefficients to the sum of the subtracted means has norm at most $\sqrt{|\Sigma_E|}/M=o(M^{-1/2})$ by its Hilbert–Schmidt norm on the full joint probability space. Restriction only reduces it. Thus the retained centered rows have Gram at least $(2-o_B(1))I/M$. Multiply by $A_5(s(H))$ and apply (BI7) to $S_cD_{\sqrt W}$. Its squared singular values are the eigenvalues of the physical Gram in (ES1). Finally $H_{\rm sc}\ge2^d$, $A_5(s(H))\asymp H$ for large $H$, and fixed exponential factors are absorbed into $c_B^d$.

The large ordinary tubes in (DO10) may be kept on the same assignment. Each of those lifts is isolated from the entire packet up to its diameter; that diameter exceeds $2s(H)$ eventually because $1/\sinh L=D^{o_B(1)}$. Use the larger of the two radii where the selections overlap. If $H_{\rm sc}\ge a_B^{-d}\sqrt D/\sinh L$, the centered band in (ES1) reaches $D^{-3+o_B(1)}$. A degree-independent lower bound for the leading physical norm still requires a stronger inverse estimate or a different physical witness. [Ordinary band on one assignment DO10](period-eigenvalues-on-simultaneous-collars-and-determinant-orbits.md#retaining-the-mean-spectrum-on-one-admissible-assignment). [Primitive period estimate](sharp-period-scale-from-the-dyadic-weil-action.md).

## The optimum on the physical row span in the scalar-limited regime

Put $`V=\mathrm{span}\{v_\nu:\nu\in\Sigma_E\}`$ with its original joint probability norm. For the single assignment $`W_*`$ in (ES5), and for every admissible assignment $W$, one has on $V$
```math
 (1-o_B(1))A_5(s(H))I_V
       \preceq (D_{W_*})|_V,\qquad
 (D_W)|_V\preceq
       [A_5(s(H_{\rm sc}))+D^{-1/6+o_B(1)}]I_V .                    \tag{ES6}
```

Here the restriction denotes orthogonal compression. To compare the retained and original norms, each full raw diagonal is $2/M+O_B(C_B^dD^{-5/2})$. The dependent pairs are exactly the two signs, while the independent-pair estimate in BI6 applies also on the diagonal after omitting these pairs. Distinct rows have zero inner product on different binary labels and total absolute off-diagonal row sum $o(1/M)$ on the same label. Subtracting the means costs $o(M^{-1/2})$ in synthesis norm as above. Thus the original row Gram is $(2I+o_B(1))/M$ in operator norm, proving the first inequality with the retained bound.

For the second, the union of active supports has height at most $H_{\rm sc}$ for every admissible assignment, by each record's scalar self-return. Off that union $p=\sum_\nu c_\nu v_\nu$ has only its subtracted means. At most two squareclasses have a given binary label, and each such label satisfies $\mathbb E_\pi W(a,i)\le D^{4/3+o_B(1)}$ by its critical collar moment. Consequently the off-support contribution to $\langle D_Wp,p\rangle$ is at most $2M^{-2}D^{4/3+o_B(1)}\sum_\nu|c_\nu|^2$. Dividing by the original norm gives (ES6). If $H=H_{\rm sc}$, one physical assignment therefore attains the optimal gain to relative error $o_B(1)$ at every direction in $V$, uniformly in the dimension. [Fiber size in the mixed binary rows](two-torsion-in-the-first-cusp-frequency.md#the-kernel-and-the-missing-binary-two-torsion). [Individual binary collar moment CM5](collar-moments-and-the-physical-period-spectrum.md).
