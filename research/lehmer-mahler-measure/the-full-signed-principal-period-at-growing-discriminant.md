# The full signed principal-period comparison at growing trace discriminant

Let $`F`$ be the even-degree trace field of a Salem number at most $`B`$; write $`d=[F:\mathbb Q]`$ and $`D=|\mathrm{disc}(F)|`$. Use the finite-split quaternion model and the permitted dyadic binary characters of (DF1). Assume $`d,D^{1/d}\to\infty`$. All periods below use the principal binary slice, with every quaternion record and its original mass. Allowing the signs and the finite coefficient vectors to enter the sum over geodesic tubes gives a sharp comparison at the exponential scale in $`d`$.

In the notation of (OT3) let $`F_R(g)`$ be the sum of the radius-$`R`$ axial one-forms with their actual evaluation vectors for a geometric input $`g`$. Use the frame metric for this input. Set $`m=m_H`$, let $`A_R=A_5(R)`$, and put
```math
 B_R(g)=\frac{\|F_R(g)\|_{\rm phys}^2}{m A_R^2},\qquad
 \mathcal B_R=\sup_{\Omega(g)\ne0} B_R(g).
```
Let $`g_*`$ minimize the one-form norm for period two on the principal mean with joint unit input $`u_1(a,i)=\sqrt h\,\mathbf1_{a=1}`$. Then for a sufficiently large **fixed** $`a>1`$, with $`H=\cosh(2R)=a^dD^2`$,
```math
 \lim (D^2\mathcal B_R)^{1/d}
   =\lim\left(D^2\inf_{s\ge1}B_s(g_*)\right)^{1/d}
   =\frac{32\pi^2}{3}.                                                 \tag{SF1}
```
The old absolute estimate used the entire frame dimension on each intersecting pair. Here a compact stabilizer bound replaces it by $`16^d\exp(o_B(d))`$ on the constant part of each common-tangent count. Equation (SF1) matches the geometric and automorphic exponents on this family. A degree-root limit leaves the subexponential factors, including those relevant to a uniform lower bound for Mahler measure, undetermined. [Period and volume conventions OT1–OT3](overlapping-tubes-and-the-principal-genus-period.md). [Signed common-tangent spectrum](nonconstant-spectrum-of-the-signed-common-tangent-operator.md).

## A bound in the actual compact frame

Give a finite group $`K`$ probability Haar measure. Let $`e`$ be a cyclic vector of a unitary representation in the canonical frame metric, so that its $`K`$-translates form a Parseval frame with this measure. Suppose $`S\subset K`$ stabilizes its line and $`J_0\subset K`$ is another subgroup. Then
```math
 \|\mathrm{proj}_{J_0} e\|^2
 \le\frac{|K|\,|J_0\cap S|}{|J_0|\,|S|}
 =\frac1{\mathrm{vol}_K(J_0S)}.                                       \tag{SF2}
```
Indeed the Parseval analysis map into functions on $`K`$ is an equivariant isometry. Its image lies in the induced line representation with the appropriate right $`S`$-character. Evaluation at the identity on that representation is represented by an $`S`$-supported character vector of squared norm $`[K:S]`$. Its orthogonal projection to the analysis image is the image of $`e`$. The two orthogonal projections, to the analysis image and to the $`J_0`$-invariants for left translation, commute. Averaging the evaluation vector over $`J_0`$ gives zero for nontrivial intersection character, and otherwise reduces its squared norm by $`[J_0:J_0\cap S]`$: distinct left $`S`$-cosets have disjoint supports. This proves (SF2) in every realized quotient. The finite compact representation of the actual one-form has this Parseval metric. [Cyclic metric LS4–LS7](orthogonal-orbit-local-system.md#2-the-compact-frame-and-its-exact-evaluation-norm). [Equivariant passage from the seed to the form](orthogonal-dyadic-planes-in-a-coxeter-salem-family.md#4-distinct-characters-survive-the-geometric-quotient).

At a marked axis let $`v\in E`$ span its rational spacelike tangent line. Its nonzero rational norm is fixed. Write $`J_v`$ for the full finite integral stabilizer fixing that vector, with the actual lattice at the given record, and let $`J_0`$ be the image of its arithmetic, time-preserving stabilizer on the finite frame. We use the product of finite congruence quotients of the ambient lattice compact through which the orbit factors. In that product $`S`$ contains the norm-one unit torus $`T`$ on the binary plane and the integral proper quaternion rotations $`H_B`$. Both are in the line fixer of the literal seed. We have, with $`n_{\rm act}`$ observed primes,
```math
       \mathrm{vol}_K(J_vS)\le 2^{n_{\rm act}}\mathrm{vol}_K(J_0 S).
                                                                         \tag{SF3}
```
The spin group of the perpendicular five-space is simply connected, absolutely almost simple and noncompact at the primary real place. By strong approximation its rational points can approximate any specified local spin lifts at the observed places while staying over the integral marked stabilizers at all other finite places. Their real images preserve the time sheet. Hence the image of $`J_0`$ contains the product of the images of the spinor kernels in the local marked stabilizers. At each place $`H_B\subset J_v\cap S`$ realizes every unit spinor class: use the two reflections in quaternion vectors of unit norms $`u`$ and $`1`$ in the split determinant lattice. These are integral also above two. A local marked element of even spinor valuation can therefore be multiplied by such a rotation to give a spin lift. The subgroup with all valuations even has index at most $`2^{n_{\rm act}}`$ in the product of the marked stabilizers; its product with $`S`$ lies in $`J_0 S`$. Taking left cosets proves (SF3). This reasoning works after transport to each integral lattice and for every choice of the binary tangent. [Strong approximation and local unit spinor classes](spinor-components-of-unit-marked-salem-lattices.md). [Strong approximation for spin groups, Schulze-Pillot, Theorem 9.15](https://arxiv.org/pdf/2008.12847#page=132).

## The cost of fixing one tangent at a finite place

Write $`O`$ for the local base ring, $`\pi`$ for its uniformizer, $`q`$ for its residue size, $`U`$ for the binary quadratic integer algebra and $`\delta`$ for the valuation of its relative discriminant. The quaternion lattice is two integral hyperbolic planes, with quadratic form isometric to the two-by-two determinant. We use $`K(j)`$ for the ambient principal congruence subgroup of depth $`j`$. At a dyadic place put $`e=v(2)`$. If $`U/O`$ is unramified or split, $`K(e)`$ stabilizes the seed line. For even $`e`$ this follows from (DF1). For odd $`e`$ the binary character has conductor at most $`e+1`$. Write $`g=1+\pi^e X`$. On the support $`(x,z)\in U^\times\times 2M_B`$, changing $`x`$ modulo $`\pi^{e+1}`$ only involves the residue binary block $`Y`$ of $`X`$. Preservation of the quadratic form at the next digit gives $`\overline B_E(x,Yx)=0`$ for all residue vectors. The associated bilinear form is alternating; in a nonsingular binary alternating space it is a multiple of the polar form, so $`Y`$ is scalar. Thus $`x`$ changes by multiplication by the same scalar unit modulo $`\pi^{e+1}`$ everywhere on the support, and the quaternion cutoff is preserved. At ramified dyadics take the pointwise depth $`j=e+O(\delta)`$ from DF1, and at odd ramified places take $`j=1`$. At unramified dyadics take $`j=e`$. All other local factors of the orthogonal orbit are lines. [Binary conductor and the actual lattice seed](dyadic-conductor-and-smaller-orthogonal-frame.md). [Good and bad orthogonal compact factors](quaternion-auxiliary-orbit-rank.md).

Scale $`v`$ locally by a base scalar to be primitive in $`U`$. For the compact on $`U\perp M_B`$, we claim
```math
       \mathrm{vol}_K\bigl(TK(j)J_v\bigr)^{-1}
                   \le C q^{4j+C\delta} .                             \tag{SF4}
```
The left side denotes the reciprocal Haar mass in the full local compact; this product of subgroups is a measurable set. Put $`l=j+\delta`$. The orbit of $`v`$ modulo $`\pi^l`$ has at most $`Cq^{5l}`$ elements. Indeed fix the two binary coordinates and solve one determinant equation in four quaternion coordinates modulo $`\pi^l`$. For first row of minimum valuation $`s<l`$, there are at most $`q^{2(l-s)}`$ choices, and the second row has at most $`q^{l+s}`$ choices by the image size of its linear equation. The zero first row has at most $`q^{2l}`$ completions. The sum is at most $`3q^{3l}`$ per binary coordinate pair.

The part of this orbit supplied by $`Tv`$ has size at least $`c q^{l-C\delta}`$. To count the norm-one units use $`u/\bar u`$ for $`u\in(U/\pi^lU)^\times`$, lifting $`u`$ to a unit before taking the ratio. At least $`(1-q^{-1})^2q^{2l}`$ residue units occur. In an integral basis $`1,w`$, equality $`a+bw=\overline{a+bw}\bmod\pi^l U`$ requires $`b(w-\bar w)=0\bmod\pi^l U`$. The discriminant of this basis generates the relative discriminant, so there are at most $`q^{l+O(\delta)}`$ fixed units. For a primitive $`v`$ in the split algebra one coordinate is a unit and determines the norm-one multiplier; in the unramified field $`v`$ itself is a unit. In the ramified field it has uniformizer valuation at most one, and multiplication loses at most a residue-field factor. This proves the stated count.

Every compact element whose image of $`v`$ is congruent to some $`tv`$ modulo $`\pi^l`$, $`t\in T`$, belongs to $`T K(j)J_v`$. To see this write its image as $`(x,z)`$. The binary coordinate is primitive and every quaternion coordinate is in $`\pi^lO`$. Choose $`u\in U`$ so that $`B_E(x,u)`$ has valuation $`s\le\delta`$; this follows from primitivity and the determinant of the polar matrix. Clear one quaternion coordinate along an isotropic basis vector $`b`$ by an integral Eichler transvection with binary parameter $`h u`$, $`h\in\pi^j O`$. The transvection sends a vector $`y`$ to
```math
 y+h B(y,b)u-\bigl(hB(y,u)+h^2 Q(u)B(y,b)\bigr)b .
```
It is a proper isometry in $`K(j)`$. To clear the chosen coordinate solve for $`h`$ with the term in parentheses equal to that coordinate. Its linear coefficient has valuation $`s`$, and its quadratic coefficient lies in $`\pi^lO`$. After division by the linear coefficient the right side lies in $`\pi^jO`$, and the resulting fixed-point equation is a strict contraction there. The other quaternion coordinates are unaltered and the binary coordinate changes by an element of $`\pi^{l+j}U`$. Repeat on the four isotropic basis vectors. The remaining binary element $`x'`$ has the exact norm of $`v`$ and is congruent to $`tv`$ modulo $`\pi^lU`$. In a field it has the same valuation as $`v`$. In the split case congruence preserves the unit coordinate and the norm fixes the valuation of the other one. Thus $`x'/v\in T`$. The congruence subgroup is normal, proving the product inclusion. Haar measure maps to uniform measure on a finite compact orbit, so the two residue counts give (SF4).

Take $`K`$ now at every active place. Normalizing the binary ideal lattice by a local norm-one change gives the same argument on each label. Combining (SF2)–(SF4), the sum $`\sum_{v\mid2}e_v\log q_v=d\log 2`$, and $`\sum_v\delta_v\log q_v=o_B(d)`$ proves, for **every** rational spacelike binary tangent and every geometric input,
```math
                  \|\mathrm{proj}_{J_0}e_i(g)\|^2
                         \le 16^d\exp(o_B(d)).                         \tag{SF5}
```
The number of active primes is $`o_B(d)`$. The bound also holds for the squared norm of any component average of transported projections, with arbitrary unit phases, by convexity. The estimates use the same projected evaluation vector as the signed one-form; no multiplicity of the finite representation appears in (SF5). [Local degree and discriminant estimates](relative-lvalue-damping.md).

## Summing the signed overlaps

Write $`c_0=2\pi^2/3`$ and $`H=a^dD^2`$. For fixed $`a\ge1`$, all heights under consideration are at most $`D^3`$ eventually. The raw squared evaluation-vector norm has the upper bound $`r(g)\le256^d\exp(o_B(d))`$ for the permitted binary extension. Coalescing orientations on a geometric lift costs at most an absolute factor in all estimates below. The diagonal of $`\|F_R(g)\|^2/(m A_R)`$ is at most $`2r(g)L`$. For the distinct lifts split the sum by the ranks of the quaternion projection. [Compact orbit-rank bound](quaternion-auxiliary-orbit-rank.md). [Double-coset normalization and diagonal](overlapping-tubes-and-the-principal-genus-period.md#a-period-representer-on-the-physical-quotient).

**Skew returns.** Their total absolute geometric charge $`Q_R^{\rm skew}`$ in the normalization of (OT2) is $`O(D^{-\epsilon_B})`$ for all sufficiently large fields at this height, with fixed $`a`$. Here is the extension of the critical-radius proof. At every first-coefficient scale $`D\le S\le a^dD^2`$, the trace box bound for an interval of size $`1\le v\ll_B S`$ is $`1+\sqrt v+v/\sqrt D\le C_{B,a}^d v^{3/4}`$. Thus the nonconcentration and nonlinear projection argument at exponents $`3/4,3/4`$ still bounds the number of second coefficients per first one by $`C_{B,a}^d S^{3/4-c}`$, with fixed $`c>0`$. Indeed $`C_{B,a}^d=S^{o_B(1)}`$ on this range. The first-coefficient bound, quaternion multiplicity, and geometric inverse-square decay then give weighted sum $`C_{B,a}^d D^{-7/2}(a^dD^2)^{7/4-c}=D^{-2c+o(1)}`$. Below $`D`$ the original small-height bounds apply. Multiplication by $`r(g)`$ preserves a power saving. [Skew estimate and nonlinear projection](overlapping-tubes-and-the-principal-genus-period.md#the-skew-contribution-at-the-critical-radius).

**Large normal ideals.** For a parallel-tangent return let $`\mathfrak q`$ be its integral normal ideal, the same at both ends. Discarding signs, its single-line intensity is $`c(\mathfrak q)`$ in (CR6). There are at most $`2\cdot2^{\omega(\mathfrak q)}`$ possible normal lines on a fixed target for that ideal, where $`\omega`$ counts distinct prime divisors. The explicit Euler factors of (CR6) and positivity give, uniformly in the target and $`X\ge1`$,
```math
 D^2\sum_{N\mathfrak q>X}\ \sum_{\rm lines}c(\mathfrak q)
       \le c_0^d\exp(o_B(d))X^{-1/2}.                                 \tag{SF6}
```
Indeed bound the factors outside $`\mathfrak q`$ by $`\zeta_F(2)`$ and sum $`4^{\omega(\mathfrak q)}/(N\mathfrak q)^2`$. Above $`X`$ this costs at most $`X^{-1/2}\zeta_F(3/2)^4`$. Both zeta values are $`\exp(o_B(d))`$ on bounded-measure families. The unrestricted sum obeys the same bound with $`X=1`$ and the unit ideal included.

For $`D^{3/2}\le Y\le D^3`$ the mean count from these lines through height $`Y`$, divided by $`V_4(\mathop{\mathrm{arcosh}}Y)/D^2`$, is at most the right side of (SF6) plus $`D^{-\epsilon}`$ for some fixed $`\epsilon>0`$. To justify restriction of (WC1), keep only the selected lines throughout its proof for the mean. The large-modulus tail of the positive divisor expansion and the total of the absolute small-modulus Fourier errors are bounded before summing over lines. Their original bounds apply to any subcollection. The remaining zero coefficients are exactly its selected intensities. Allow all incoming binary labels for this upper bound. Summing dyadic heights with the factor $`O(Y^{-2})`$ of (OT1), the large-ideal absolute charge at $`H`$ is bounded by
```math
 C\,\frac H{D^2}\left(c_0^d\exp(o_B(d))X^{-1/2}+D^{-\epsilon'}\right).
                                                                         \tag{SF7}
```
Below $`D^{3/2}`$ the unrestricted weighted count saves a power of $`D`$ by (OT4)–(OT5); we decrease $`\epsilon'>0`$ to include it. [Single-line intensities and multiplicities](counting-coplanar-returns-from-every-binary-label.md). [Finite-height divisor tail and zero-mode error](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md). [Local factor sparsity](relative-lvalue-damping.md).

**Small normal ideals.** Retain the lines with $`N\mathfrak q\le X`$, taking $`X=K_1^d`$ for a fixed $`K_1>1`$. Integrate the signed one-form inner products in each arithmetic four-orbifold fixing a marked rational ray. In the normalization $`\|F_R\|^2/(m A_R)`$, the constant term from that component is bounded by an absolute constant times
```math
     A_R\,\frac{m_C}{m}\,c(\mathfrak q_C)\,16^d\exp(o_B(d)).
```
Here $`m_C`$ counts the selected distinct centers with reciprocal stabilizer weights. Their density $`m_C/\mathrm{vol}(O_C)`$ is at most the single-line intensity $`c(\mathfrak q_C)`$: the fixed-field orbital count seen from any center is bounded by the count for that line with all source labels. The component averages of the **signed** vectors have the bound (SF5), also after combining the at most two orientations at a center. Both choices of marked ray are taken with total factor $`1/2`$; each distinct coplanar pair has precisely one common tangent line. Summing $`m_C c(\mathfrak q_C)/m`$ counts at most a fixed multiple of the target mean of the sum of its line intensities. Formula (SF6) with the unrestricted sum therefore gives at most $`D^{-2}c_0^d\exp(o_B(d))`$.

For completeness, the error in replacing the entire retained signed sum by these invariant components is at most
```math
         r(g)\,\exp(o_{B,a,K_1}(d))\, X^{3/2}
```
in the same normalization. In (CTO9)–(CTO11) the absolute point-operator error per marked incidence is bounded by a polynomial in $`1+\log H`$, uniformly on $`N\mathfrak q\le X`$; even that weaker estimate suffices here. At any record the number of marked incidences is at most $`4\sum_{N\mathfrak q\le X}2^{\omega(\mathfrak q)}\le4 X^{3/2}\zeta_F(3/2)^2`$. Each carries a vector of squared norm at most $`r(g)`$, up to bounded orientation multiplicity. Finally $`\log D=O_B(d\log(2d))`$. This estimates the total error irrespective of the number of quaternion records or components. [Point-operator bound for finitely many common tangents](nonconstant-spectrum-of-the-signed-common-tangent-operator.md). [Trace-discriminant growth](second-moment-of-realized-rank-one-returns.md).

For example, take $`K_1=2^{12}`$ and $`a=2^{40}`$. In (SF7), $`256 K_1^{-1/2}<16`$. In the small-ideal error $`256 K_1^{3/2}/a<1`$. Since $`A_R\asymp H`$, after division by $`A_R`$ these errors and the diagonal are below the retained upper scale. We obtain, uniformly over the actual cyclic inputs,
```math
       \mathcal B_R\le D^{-2}(16c_0)^d\exp(o_B(d)).                    \tag{SF8}
```
The additional factor $`a^d`$ in height absorbs the geometric errors while leaving the main term in (SF8) independent of $`a`$.

## Lower bound from the same principal period

Set $`z=\mathcal T u_1`$, $`\mu_1=hL\|z\|^2`$, and let $`V_{\rm src},V_{\rm tgt}`$ be the original volume normalizations. The principal coordinate belongs to the unit-frequency subgroup. Its unweighted lower bound, together with the full sharp norm, gives
```math
         \mu_1=D^{-2}(64\pi)^{-d}\exp(o_B(d)).
```
For $`g_*`$ the principal period divided by $`\sqrt h`$ equals two. Pair the corresponding closed form with $`F_s(g_*)/(m A_s)`$ for any $`s\ge1`$. Cauchy–Schwarz therefore gives $`4\le V_{\rm tgt}N(g_*)B_s(g_*)/(hm)`$. The exact minimum is $`N(g_*)=2\kappa_6\sigma^2/(L^2 V_{\rm src}\langle\mathcal R^\dagger z,z\rangle)`$, and $`z`$ is in the positive range of $`\mathcal R`$. Consequently
```math
 B_s(g_*)\ge
  \frac{2L\mu_1}{(\kappa_6\sigma^2 V_{\rm tgt}/(m V_{\rm src}))\,
                    \|\mathcal R\|}.                                   \tag{SF9}
```
The volume and mass factors in (PN2), (PN7) with finite-split quaternion algebra give $`\kappa_6\sigma^2 V_{\rm tgt}/(m V_{\rm src})\le(3/(512\pi^3))^d\exp(o_B(d))`$, by direct multiplication before inserting any frame dimension. The compact scalar bound gives $`\|\mathcal R\|\le4^{-d}\exp(o_B(d))`$. Since $`\log L=o_B(d)`$, (SF9) yields $`B_s(g_*)\ge D^{-2}(32\pi^2/3)^d\exp(-o_B(d))`$, uniformly in $`s`$. The upper bound (SF8) holds in particular for that very input. This proves (SF1). [Unit-coordinate scale](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows). [Period-two minimum](explicit-returns-of-the-principal-salem-axis.md#testing-unequal-radii-on-the-joint-packet). [Finite-split quaternion source](quaternion-ramification-source-choice.md). [Physical source volume and mass](direct-probability-norm-budget.md). [Compact scalar norm SC3–SC5](split-quaternion-comparison-with-the-binary-compact-gram.md).

## Which marked directions carry the minimizing period?

There is a positive expression independent of the tube radius. Over all oriented tangent components define
```math
 \mathcal M(g)=\frac{1}{2m}\sum_C
        \frac{\|\sum_{x\in C}w_x^{-1}\,\mathrm{proj}_{J_C}V_x(g)\|^2}
             {\mathrm{vol}(O_C)} .                                    \tag{SF10}
```
Here $`V_x`$ is the coalesced signed vector at the center, $`J_C`$ is the arithmetic stabilizer of the oriented ray, and transport in its invariant space identifies the fibers. Each component has a single normal ideal; including all components with that ideal makes both endpoint selections simultaneously. The nonnegative series converges by (SF5) and (SF6), with the portion above $`X`$ at most $`D^{-2}(16c_0)^d\exp(o_B(d))X^{-1/2}`$. Indeed its summands are $`m_C\rho_C\|\bar V_C\|^2/(2m)`$, where $`\rho_C=m_C/\mathrm{vol}(O_C)`$.

For **any** fixed $`b>0`$, choose $`K_1`$ and then $`a`$, both fixed, sufficiently large in terms of $`b`$. At $`\cosh(2R)=a^d D^2`$,
```math
       \left|B_R(g)-\tfrac43\mathcal M(g)\right|
               \le D^{-2}(16c_0)^d e^{-bd}                             \tag{SF11}
```
uniformly for all geometric inputs and sufficiently large fields. For the retained ideals (CTO9) has exactly the constant $`4/3`$ multiplying the square of the weighted invariant sum divided by the four-orbifold volume after normalizing by $`A_R^2`$. The $`1/2`$ in (SF10) accounts for the two rays. For the others use the absolute off-diagonal estimate (SF7) and the positive tail of (SF10); the skew and coincident-axis terms have the previous bounds. Specifically choose $`256 K_1^{-1/2}<16e^{-2b}`$ and $`256 K_1^{3/2}/a<e^{-2b}`$. These strict inequalities absorb the subexponential factors. This proves (SF11) without a sign assumption on omitted pairs.

Consequently $`(D^2\mathcal M(g_*))^{1/d}\to16c_0`$. More precisely, for every fixed $`\epsilon>0`$, the terms with $`N\mathfrak q\le e^{\epsilon d}`$ carry a fraction $`1-O(e^{-\epsilon d/2+o_B(d)})`$ of this mass. Their summed weights $`m_C\rho_C/(2m)`$ are at most $`D^{-2}c_0^d\exp(o_B(d))`$. At least one physical component in this range therefore satisfies $`\|\bar V_C(g_*)\|^2\ge16^d\exp(-o_B(d))`$. Along any such sequence of fields a diagonal choice of $`\epsilon\downarrow0`$ gives components with $`N\mathfrak q=\exp(o_B(d))`$ and $`\|\bar V_C(g_*)\|^{2/d}\to16`$. Thus some low-norm tangent directions retain almost the largest possible invariant contribution in degree-root scale for the actual period minimizer. A uniform Mahler gap requires information finer than this scale.

In the original volume and period normalizations this also gives a one-sided comparison retaining all finite factors. For any fixed $`b>0`$, along these families,
```math
 \mathcal M(g_*)\ge
 \frac{3 h m L^2 V_{\rm src}\langle\mathcal R^\dagger z,z\rangle}
      {2\kappa_6\sigma^2 V_{\rm tgt}}\,\bigl(1-O_B(e^{-bd})\bigr).      \tag{SF12}
```
Indeed $`B_R(g_*)\ge4hm/(V_{\rm tgt}N(g_*))`$ at every radius. Apply (SF11) with exponent $`2b`$ and the degree-root lower bound (SF9), so its additive error is an $`O_B(e^{-bd})`$ fraction of the exact positive right side before introducing the error. Substitute the exact minimum for $`N(g_*)`$. The arithmetic expression on the left weights coherently signed finite vectors. Bounding its ratio to the right finely enough along sequences with $`L\to0`$ remains open.

There is also a size-ordered tail for the arithmetic contributions to this particular period. Group (SF10) for $`g_*`$ by the normal ideal and divide by $`\mathcal M(g_*)`$. Write $`p_{(j)}`$ for the resulting nonnegative weights in decreasing order. For every $`0<\epsilon<1`$, uniformly in $`j`$ and $`n\ge1`$,
```math
 p_{(j)}\le \exp(o_{B,\epsilon}(d))\,j^{-2+\epsilon},\qquad
 \sum_{j>n}p_{(j)}
       \le \min\{1,\exp(o_{B,\epsilon}(d))\,n^{-1+\epsilon}\}.          \tag{SF13}
```
Indeed a single ideal of norm $`Q`$ contributes at most $`D^{-2}(16c_0)^d\exp(o_B(d))4^{\omega(\mathfrak q)}Q^{-2}`$ by (CR6) and (SF5). For any fixed $`\eta>0`$, $`4^{\omega(\mathfrak q)}\le Q^\eta\exp(o_{B,\eta}(d))`$: primes of norm at least $`4^{1/\eta}`$ are absorbed in $`Q^\eta`$, and there are $`o_B(d)`$ remaining prime ideals in the field. The number of ideals of norm at most $`Y`$ is at most $`Y^{1+\eta}\zeta_F(1+\eta)`$. Counting weights above a given level and dividing by the degree-root lower bound for $`\mathcal M(g_*)`$ gives an exponent $`-(2-\eta)/(1+\eta)`$ for the ordered weights. Take $`\eta`$ sufficiently small and sum the resulting bound. This is a tail in normal ideals of the actual coherent mass. The subexponential prefactor can vary with the field; (SF13) alone gives no degree-independent number of ideals retaining a fixed fraction.
