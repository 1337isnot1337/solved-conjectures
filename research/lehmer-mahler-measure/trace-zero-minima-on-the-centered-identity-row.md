# The trace-zero threshold on the centered Salem identity row

In the even-degree Salem packet, assume that the quaternion algebra over the totally real trace field is definite at infinity and split at every finite place. Write $`d`$ for the trace degree, $`D`$ for its field discriminant, $`L`$ for the primitive positive relative-unit period and $`B`$ for a fixed Salem ceiling. The estimates involving period mass are for $`d,D^{1/d}\to\infty`$. On the principal binary slice let $`b_1(i)=r_i(1)-1/M`$ be the centered identity row, with proper quaternion probability $`\pi`$. Let $`\mu`$ be the probability proportional to $`\pi_i|b_1(i)|^2`$ on the active records $`r_i(1)>0`$. These records carry a fraction $`1-o_B(1)`$ of the row's squared norm. Each active lattice is properly isometric to its maximal right order $`R`$ by dividing by any vector of norm one. [Identity row and its scalar height SR1–SR5](the-first-scalar-return-on-records-representing-one.md).

The short-arc argument on this row uses the necessary condition that $`R`$ contain a nonzero $`z-\bar z`$ with small norms. We determine the transition for this condition on the actual record measure. Every active order supplies such a vector at primary length $`C^d\sqrt D`$. At primary length $`D^{1/2+\epsilon}`$ almost every active order has three independent examples. This fixes the discriminant exponent of collar certificates obtained by deleting records on the basis of these vectors alone.

## Counting in the projected quaternion lattice

Write $`|v_\sigma|=\sqrt{N_B(v)_\sigma}`$ for Euclidean length at a real embedding. For a maximal order put $`T_R=(1-\mathrm{conj})R`$ in the product of its purely imaginary three-spaces. Let $`B(X)`$ impose $`|v_0|\le X`$ at the primary place and $`|v_\sigma|\le1`$ elsewhere. Then

```math
 \mathop{\mathrm{covol}} T_R=2^dD^{3/2},\qquad
 \#(T_R\cap B(X))\ \ge\ (\pi/12)^d X^3/D^{3/2}.                  \tag{TQ1}
```

The full norm polar is perfect over every finite completion, by the determinant model on the two-by-two matrix ring. The dual of $`R`$ for the absolute trace of that polar is therefore $`\mathfrak d_F^{-1}R`$, where $`\mathfrak d_F`$ is the absolute different. Its index over $`R`$ is $`D^4`$. The traced polar equals twice the Euclidean inner product in real dimension $`4d`$, giving Euclidean covolume $`2^{-2d}D^2`$ for $`R`$. The scalar sublattice $`R\cap F=O_F`$ is primitive and has Euclidean covolume $`\sqrt D`$. A basis of this integral sublattice extends to a basis of $`R`$ over the integers. Taking an orthogonal projection perpendicular to the scalars divides the covolume by $`\sqrt D`$. Multiplication by two in the remaining $`3d`$ dimensions takes the projected lattice onto $`T_R`$, proving the first identity even at dyadic primes. [Finite lattice normalization](integral-binary-coefficients-and-coplanar-axis-counts.md#a-local-calculation-on-the-quaternion-complement).

Average the number of points of a translate of $`T_R`$ in the half-sized body $`\tfrac12 B(X)`$ over a fundamental domain. The mean is its volume divided by the covolume. A translate attaining at least the mean gives just as many distinct differences in $`T_R\cap B(X)`$ by subtracting one of its points. Each three-ball of radius $`1/2`$ has volume $`\pi/6`$. This proves the second inequality. In particular the first nonzero vector appears by $`X=(24/\pi)^{d/3}\sqrt D`$ in every order.

## The three successive minima on the physical measure

Let $`X_j(R)`$ be the least $`X`$ for which $`T_R\cap B(X)`$ contains $`j`$ vectors independent over the trace field, $`1\le j\le3`$. At the primary place their real ranks equal their field ranks by testing minors in an $`F`$-basis. Let $`Y(R)`$ denote the first nonzero length with compact radii two instead of one. For sufficiently large fields and $`0<u\le\sqrt D`$,

```math
                      \mu\{Y\le u\}\le C_B^d u^2/D.                 \tag{TQ2}
```

Indeed the nonzero trace-zero vector $`v`$ has totally positive integral norm $`\xi`$ with primary bound $`u^2`$ and compact bounds four. For $`u\ge1`$ there are at most $`C^d u`$ candidate norms by the ideal-box estimate. For each candidate the pair $`(e,ev)`$ in the active lattice has norms $`1,\xi`$ and polar entry zero, where $`e`$ is the chosen norm-one vector. Its proper mean count is at most $`C_B^d D^{-5/2}u`$ by the independent-pair estimate at discriminant $`(4\xi)`$. Passing to the active squared identity-row measure costs at most $`C_B^dM`$ by (SR3), and $`M\le C^dD^{3/2}`$. For $`u<1`$ these arguments first give $`C_B^d/D`$. The nonzero integral absolute norm of $`\xi`$ forces $`u\ge2^{1-d}`$ whenever the event occurs, so increasing $`C_B`$ gives (TQ2) as stated. [Ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Fixed-trace proper quaternion mean DCQ2](centered-quaternion-coefficients-across-diagonal-cusps.md#quaternion-pairs-with-two-fractional-ideals).

For any $`X\ge\sqrt D`$ the successive upper tails satisfy

```math
 \mu\{X_2>X\}\le C_B^d(\sqrt D/X)^4,\qquad
 \mu\{X_3>X\}\le C_B^d\sqrt D/X .                                   \tag{TQ3}
```

Put $`N=(\pi/12)^d X^3/D^{3/2}`$. On $`Y>u`$, different points counted by (TQ1) have primary coordinates more than $`u`$ apart, because their differences have compact lengths at most two. If the points span primary dimension at most $`j-1`$, disjoint balls of radius $`u/2`$ in this subspace give at most $`(1+2X/u)^{j-1}`$ points. When $`N\ge4^{j-1}`$ take $`u=4X N^{-1/(j-1)}`$. Then the packing upper bound is strictly below $`N`$. For $`X\ge C^d\sqrt D`$ with a sufficiently large absolute $`C`$, this $`u`$ is at most $`\sqrt D`$. For $`j=2`$ this gives $`4(12/\pi)^d D^{3/2}/X^2`$, and for $`j=3`$ it gives $`4(12/\pi)^{d/2}D^{3/4}/\sqrt X`$. Thus (TQ2) yields both claims. Smaller $`X\ge\sqrt D`$ are covered by the trivial probability bound after enlarging the constants.

In particular, for fixed $`\epsilon>0`$ all three $`X_j`$ lie between $`D^{1/2-\epsilon}`$ and $`D^{1/2+\epsilon}`$ outside a set of $`\mu`$-mass at most $`D^{-\epsilon+o_B(1)}`$. The lower tail uses $`Y\le X_1`$. Replacing $`Y`$ by its deterministic lower bound $`2^{1-d}`$ in the packing argument gives $`X_2\le C^dD^{3/4}`$ and $`X_3\le C^dD^{3/2}`$ for every order. In particular $`\mathbb E_\mu X_3\le C_B^d\sqrt D`$ by integrating (TQ3) up to that endpoint and using $`\log D=O_B(d\log(2d))`$. [Bounded-measure discriminant estimate](second-moment-of-realized-rank-one-returns.md).

## What the exclusion can certify for the weighted period

A nonscalar principal contact of height at most $`H`$ supplies $`v\in T_R\setminus\{0\}`$ with compact lengths at most two and primary length at most $`2\sqrt{1+H^2\sinh^2 L}`$, by (SR2). On any active record whose assigned positive radius $`s`$ is certified by excluding all such vectors at $`H=\cosh(2s)`$, (TQ1) implies

```math
                   H\le C^d\sqrt D/\sinh L.                          \tag{TQ4}
```

This is an upper bound on this exclusion test. To obtain a contact from a vector counted by (TQ1), one must also satisfy the binary Gram and integral completion conditions.

More precisely, consider admissible assignments using this exclusion for every active record of positive radius, with arbitrary radii on inactive records. Write $`H_{\rm sc}`$ for the first principal scalar return and $`W=A_5(s)`$. Their optimal identity-row gain satisfies

```math
 c_B^d\min(H_{\rm sc},\sqrt D/\sinh L)
 \ \le\ \sup_W\frac{\mathbb E_\pi W|b_1|^2}
                          {\mathbb E_\pi|b_1|^2}
 \ \le\ C_B^d\min(H_{\rm sc},\sqrt D/\sinh L).                    \tag{TQ5}
```

For the lower bound choose $`H=\min(H_{\rm sc},a_B^{-d}\sqrt D/\sinh L)`$ with $`a_B`$ sufficiently large. Since $`L\le\log B`$, (TQ2) gives $`\mu`$-loss $`O(2^{-d})`$ at $`u=2\sqrt{1+H^2\sinh^2 L}`$. The inactive squared mass is negligible by (SR3). On the retained records there is no nonscalar contact through $`H`$, and every scalar contact has height at least $`H_{\rm sc}`$. Give these records radius $`\tfrac12\mathrm{arcosh}H`$ and omit the others. This is the admissible open-tube argument of (SR4), with the period dependence retained. Both candidate cutoffs grow, and $`A_5(\tfrac12\mathrm{arcosh}H)\asymp H`$. For the upper bound use (TQ4) and the scalar self-contact on every active record. The inactive part of the quotient is at most $`D^{-1/6+o_B(1)}`$ by (SR4). These facts give the two inequalities on the original proper probability space. [Scalar self-contact and identity-row optimization](the-first-scalar-return-on-records-representing-one.md#optimizing-this-witness-rather-than-its-pointwise-maximum).

The lower construction is physical. Testing its Gram against the normalized output realizing $`b_1`$ gives the unconditional estimate

```math
 \sup_{W\ \mathrm{admissible}}\|S_1D_WS_1^*\|
 \ \ge\ \frac{c_B^d}{LD^2 M}\min(H_{\rm sc},\sqrt D/\sinh L).      \tag{TQ6}
```

This retains an additional factor $`1/\sinh L`$ when the trace-zero cutoff is the smaller one. Conversely, on the restricted assignments of (TQ5), the contribution of the orthogonal input projection onto $`\mathbb C b_1`$ for any unit output is at most $`D^{-2+o_B(1)}`$. Indeed the ordinary unweighted centered bound gives squared projection norm at most $`D^{-5/2+o_B(1)}`$, and (TQ5) multiplies it by at most $`C_B^d\sqrt D/\sinh L`$. The primitive Salem period satisfies $`|\log L|=o_B(d)`$ by Dobrowolski. Larger actual collars at active records require information about which of their short trace-zero vectors complete to genuine arcs. The full centered optimum and the uniform Mahler gap remain open. [Identity-chart inverse cost BI1–BI5](absolute-cost-of-the-degree-one-brandt-projectors.md). [Primitive period estimate](sharp-period-scale-from-the-dyadic-weil-action.md).

## An exact rank-three first shell

Take $`F=\mathbb Q(\phi)`$ with $`\phi^2=\phi+1`$, $`\phi>1`$, and the Hamilton quaternion algebra. In coordinates $`1,i,j,k`$, an order over $`O_F`$ has basis

```math
 1,\quad i,\quad (1+i+j+k)/2,\quad (1-\phi+\phi i+k)/2.
```

The products of the basis elements belong to their span. The norm-polar Gram has diagonal two. Its six upper entries in row order are $`0,1,1-\phi,1,\phi,1`$, giving determinant one. Thus this is a polar-unimodular maximal order in the finite-split genus. Its difference lattice consists of the triples $`(u,v,w)\in O_F^3`$ satisfying $`u+(\phi-1)v-\phi w\in2O_F`$. Basis columns are $`(2,0,0),(1,1,1),(\phi,0,1)`$, giving squared Euclidean covolume $`2000=2^4 5^3`$ at the two embeddings, in agreement with (TQ1).

For compact length at most one, the first three minima have the common value

```math
               X_1=X_2=X_3=\sqrt{3+4\phi}.                         \tag{TQ7}
```

To verify completeness, restrict the primary length to four. Any single coordinate $`c=a+b\phi`$ then satisfies $`|c|\le4`$ and $`|c'|\le1`$, so $`|b|\le5/\sqrt5`$ and $`|a|\le1+2|\phi'|`$. The only coordinate values are $`0,\pm1,\pm\phi,\pm(1+\phi)`$. The length bounds and the congruence give exactly the twelve vectors obtained from $`(\phi,1+\phi,0)`$ by cyclic permutations and independent sign changes. Each has squared primary norm $`3+4\phi<16`$. Three are independent over $`F`$. The bounded calculation can be repeated in PARI/GP.

```gp
ph = Mod(y,y^2-y-1); F = nfinit(y^2-y-1);
positive(z) = if(z==0,0,nfeltsign(F,z)[2]);
conjugateF(z) = subst(lift(z),y,1-ph);
integral(z) = denominator(polcoef(lift(z),0))==1 && denominator(polcoef(lift(z),1))==1;
cs = [0,1,-1,ph,-ph,1+ph,-1-ph]; vs = List();
{for(i=1,#cs,for(j=1,#cs,for(k=1,#cs,
  my(u=cs[i],v=cs[j],w=cs[k],n=u^2+v^2+w^2);
  if(n!=0 && positive(16-n)>=0 && positive(1-conjugateF(n))>=0 &&
     integral((u+(ph-1)*v-ph*w)/2), listput(vs,[n,[u,v,w]~]))
)));}
ns = Set(vector(#vs,i,vs[i][1])); rank = matrank(Mat(vector(#vs,i,vs[i][2])));
if(#vs!=12 || ns!=[3+4*ph] || rank!=3,error("first shell"));
print([#vs,lift(ns[1]),rank]);
```
