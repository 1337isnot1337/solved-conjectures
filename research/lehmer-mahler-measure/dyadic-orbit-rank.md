# The literal cyclic source has orthogonal orbit rank at most sixteen to the degree

For the unchanged finite Schwartz vector in the cyclic-source construction, its orbit under the full lattice stabilizer has dimension at most $`16^d\exp(o_B(d))`$ at bounded Mahler measure. The proof includes every relatively ramified dyadic place; large absolute ramification is charged to the exponent $`4e`$, with only a fixed power of the original relative discriminant left over.

This bounds the actual orthogonal orbit span. It does not bound the compressed Rallis energy or the density of the lattice stabilizer relative to a maximal-order quotient. Those factors remain in the cyclic orbit-frame comparison, so the rank theorem alone does not give a Salem gap.

## 1. The unchanged local function and the rank target

Use the [literal CT5--CT7 vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector) and the [ST13 lattice and cyclic source](spectral-trimming-and-cyclic-source.md#6-the-coarser-fixer-has-no-absolute-different-level). At a dyadic place let $`F/\mathbb Q_2`$ have integer ring $`O`$, uniformizer $`\pi`$, residue cardinality $`q`$ and $`e=v_F(2)`$. Let $`E/F`$ be quadratic etale. The normalized auxiliary ideal is $`O`$ here, so the actual lattice and quadratic form are

```math
 L=O_E\perp O\perp O,\qquad
 Q=N_{E/F}+u^2+3v^2,\qquad
 K_0=O(Q,F)\cap GL_O(L).
```

Using the full orthogonal stabilizer only enlarges the orbit compared with the special orthogonal group. Let $`z`$ be the actual anti-invariant CT local generator and $`\lambda=(z,\cdot)_E`$, interpreted as the product over factors in the split case. Retain exactly

```math
 \Psi(x,u,v)=\lambda(x)1_{O_E^\times}(x)1_O(u)1_O(v),
 \qquad r_\Psi=\dim_{\mathbb C}\mathop{\mathrm{span}}K_0\Psi.
```

The split unit cutoff requires both binary coordinates to be units. No scalar choice for $`z`$, source projection or test-function replacement is made. CT gives additive constancy modulo $`4O_E`$ if $`E/F`$ is unramified, and modulo $`4\mathfrak P_E`$ if it is ramified. It also gives the actual norm-one torus covariance.

The local bounds proved below are

```math
 \begin{aligned}
 r_\Psi&\le q^{4e}(1-q^{-1})&&\text{if }E/F\text{ is an unramified field},
 \\ r_\Psi&\le q^{4e}(1+q^{-1})&&\text{if }E=F\times F,
 \\ r_\Psi&\le2q^{4e+36\delta}&&\text{if }E/F\text{ is ramified},
 \end{aligned}
 \qquad \delta=v_F(\mathfrak d_{E/F}).
```

For any ideal $`\mathfrak a\subset O`$, write $`K_0(\mathfrak a)`$ for the kernel of the action on $`L/\mathfrak a L`$.

## 2. In the relatively unramified case, the kernel modulo two fixes a line

Assume first that $`E/F`$ is unramified, including the split algebra. Choose an integral norm-plane basis with unimodular polar matrix $`S`$. Put $`H=\mathop{\mathrm{diag}}(1,3)`$, so the auxiliary polar matrix is $`2H`$. Write an actual isometry in blocks as

```math
 g=\begin{pmatrix}A&B\\C&D\end{pmatrix}.
```

Over $`R=O/2O`$, the polar radical is precisely the auxiliary rank-two summand. Consequently $`B=0`$ modulo two, $`A,D`$ are invertible modulo two, and $`\det A=1`$ modulo two. These assertions hold over the possibly nonreduced ring $`R`$, since the norm-plane polar matrix remains invertible there.

Now suppose $`g\in K_0(2)`$. Write $`A=I+2A_1`$, $`C=2C_1`$ and $`D=I+2D_1`$. The cross-block equation is

```math
 A^{\mathsf T}SB+2C^{\mathsf T}HD=0.
```

Since $`A,S`$ are invertible over $`O`$, it forces $`B`$ to be divisible by four. Norm preservation at $`(x,0)`$ gives

```math
 B_E(x,A_1x)\in2O\qquad(x\in O_E).
```

Modulo two, $`S`$ is a unit multiple of $`\begin{pmatrix}0&1\\1&0\end{pmatrix}`$. Evaluate the last identity on the two basis vectors and their sum. The off-diagonal entries of $`A_1`$ vanish and its diagonal entries agree modulo two. Thus, for some $`t\in1+2O`$,

```math
 A=tI\pmod4,\qquad B=0\pmod4.\tag{OR1}
```

Every binary coordinate of a point in $`L`$ is multiplied by $`t`$ modulo $`4O_E`$. Unit support is preserved, and CT's additive constancy gives

```math
 g\Psi=\lambda(t)\Psi.\tag{OR2}
```

An inverse-action convention replaces $`t`$ by its inverse, which has the same quadratic character. Points outside $`L`$ remain outside $`L`$ and have value zero. Hence $`K_0(2)`$ lies in the actual line stabilizer $`H_\Psi`$. The vector itself need not be fixed.

## 3. Count the relatively unramified reduction image

Set $`h=\lfloor e/2\rfloor`$ and $`k=\lceil e/2\rceil`$. Then $`h+k=e`$. The ring $`R`$ has $`q^e`$ elements; its additive square map has kernel of size $`q^h`$ and image $`R^2`$ of size $`q^k`$. Among the squares, $`q^{k-1}`$ are nonunits.

The norm modulo two is $`xy`$ plus a square of an $`R`$-linear form. In the split case this is immediate. Otherwise choose an unramified generator with polynomial $`X^2-X+t`$, where $`t`$ is a Teichmuller lift whose residue gives an irreducible polynomial. Its norm modulo two is $`x^2+xy+ty^2`$; $`t`$ is a square in $`R`$ because Teichmuller units have odd order. This changes only the integral basis, not the literal function.

Norm preservation modulo two says that $`Q_E(Ax)-Q_E(x)`$ is a square of a linear form, namely $`Q_{\rm aux}(Cx)`$. For

```math
 A=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in SL_2(R),
```

this is equivalent to $`ac,bd`$ being squares. If $`a`$ is a unit, equivalently $`c/a`$ and $`b/a`$ are squares, with $`d=a^{-1}+bc/a`$. There are $`|R^\times|q^{2k}`$ choices. If $`a`$ is not a unit, then $`c`$ is a unit. Swap the two rows; the lower-left ratio $`a/c`$ must now be a nonunit square. This gives $`|R^\times|q^{2k-1}`$ choices. Therefore

```math
 \#A=(1-q^{-2})q^{e+2k}.\tag{OR3}
```

For each $`A`$, the equation for $`C`$ determines the squares of its two column sums. Choose at most $`q^h`$ roots for each sum and then the first row freely. Hence

```math
 \#C\le q^{2e+2h}.\tag{OR4}
```

The auxiliary block satisfies $`D^{\mathsf T}D=I`$ and $`\det D=1`$ modulo two. Indeed $`\det g=\pm1`$ reduces to one, and $`\det A=1`$. Thus $`D=\begin{pmatrix}a&b\\b&a\end{pmatrix}`$ modulo two. Since $`B`$ is divisible by two, the actual first auxiliary norm identity gives $`a^2+3b^2=1`$ modulo four. Set $`s=a+b`$ modulo two. Then

```math
 s^2=1\pmod2,\qquad b=\frac{s^2-1}{2s}\pmod2.\tag{OR5}
```

The quotient is well-defined: changing a lift $`s`$ by $`2u`$ changes its square by a multiple of four. There are exactly $`q^h`$ possible $`s`$, since $`(s-1)^2=0`$ in $`R`$. Thus there are at most $`q^h`$ possible $`D`$. Since $`B=0`$ modulo two,

```math
 [K_0:K_0(2)]\le(1-q^{-2})q^{5e+h}.\tag{OR6}
```

This counts the image from above. It does not assert that every counted triple $`A,C,D`$ lifts to an actual isometry.

## 4. Two literal compact tori fix the line

The binary norm-one torus $`T_E(O)`$ acts by the actual CT quadratic character. Its reduction image has size

```math
 \begin{cases}
 (q+1)q^{e-1},&E/F\text{ an unramified field},
 \\ (q-1)q^{e-1},&E=F\times F.
 \end{cases}\tag{OR7}
```

These are the norm-kernel sizes in the quadratic etale ring modulo $`\pi^e`$. Surjectivity of norms on principal units lifts every such reduction to a norm-one unit.

There is also an auxiliary torus that fixes $`\Psi`$ itself. Let $`K=F(\sqrt{-3})`$, allowing the split algebra. It is unramified or split: $`\theta=(1+\sqrt{-3})/2`$ satisfies a polynomial with unit discriminant $`-3`$. The auxiliary lattice is the order

```math
 O[\sqrt{-3}]=O+2O_K.\tag{OR8}
```

Multiplication by a norm-one element $`a+b\sqrt{-3}`$ preserves this order and its norm. Its matrix is $`\begin{pmatrix}a&-3b\\b&a\end{pmatrix}`$, and it fixes the auxiliary indicator.

Every $`s\in R`$ with $`s^2=1`$ lifts to such an element congruent to $`s`$ modulo $`2O_K`$. Choose a unit lift of $`s`$ and solve $`N_{K/F}(u)=s^{-2}`$ with $`u\in1+2O_K`$. The norm is surjective onto $`1+2O`$: in the unramified case, successive corrections follow from the surjective residue trace and

```math
 N(1+\pi^j y)=1+\pi^j\mathop{\mathrm{Tr}}(y)\pmod{\pi^{j+1}},
 \qquad j\ge1.
```

Completeness gives the lift starting at $`j=e`$; the split case is immediate. Then $`su\in O+2O_K`$ has norm one. Its reduction has $`a+b=s`$, and OR5 makes its reduction matrix unique. Conversely every auxiliary norm-one matrix has this form. Thus the auxiliary torus has exactly $`q^h`$ reductions. The two tori occupy separate diagonal blocks, so their image in $`H_\Psi`$ has size the product of OR7 and $`q^h`$. This is the line-fixing subgroup used below. (OR9)

## 5. The relatively unramified rank bound

By OR2 the projective orbit is counted in the finite reduction image. Dividing OR6 by the subgroup just counted gives

```math
 r_\Psi\le\#\{\text{projective }K_0\text{ translates of }\Psi\}
 \le
 \begin{cases}
 q^{4e}(1-q^{-1}),&E/F\text{ an unramified field},
 \\ q^{4e}(1+q^{-1}),&E=F\times F.
 \end{cases}\tag{OR10}
```

Every projective translate spans one complex line. No vector-stabilizer index is identified with the orbit dimension, and no spinor-character line replaces the function.

## 6. Ramified binary planes with small relative discriminant

Now let $`E/F`$ be ramified, with relative discriminant exponent $`\delta`$. We will prove

```math
 r_\Psi\le2q^{4e+36\delta}.\tag{RR1}
```

Choose an $`E`$-uniformizer $`\theta`$. Then $`O_E=O[\theta]`$ and, in this integral basis,

```math
 Q_E(x,y)=x^2+txy+ny^2,\qquad v(n)=1,\quad v(t)\ge1.
```

The terms of $`t^2-4n`$ have different valuation parity, so $`\delta=\min(2v(t),2e+1)`$. First assume $`\delta\le e`$. Then

```math
 \delta=2s,\qquad s=v(t)\ge1,\qquad2s\le e.\tag{RR2}
```

Put $`S=\begin{pmatrix}2&t\\t&2n\end{pmatrix}`$. The matrix $`S/\pi^s`$ is integral unimodular and is a unit multiple of $`\begin{pmatrix}0&1\\1&0\end{pmatrix}`$ modulo $`\pi^{e-s}`$. Reducing the full polar form divided by $`\pi^s`$ modulo $`\pi`$ shows that $`A`$ is invertible. The cross equation $`A^{\mathsf T}SB+2C^{\mathsf T}HD=0`$ then forces $`B`$ to be divisible by $`\pi^{e-s}`$. The binary isometry equation, divided by $`\pi^s`$ and reduced modulo $`\pi^{e-s}`$, gives

```math
 \det A=1\pmod{\pi^{e-s}}.\tag{RR3}
```

All these conditions come from actual integral isometries.

## 7. The ramified binary and lower-left blocks modulo two

Retain $`R,h,k`$ from Section 3, and write $`A=\begin{pmatrix}a&b\\c&d\end{pmatrix}`$ over $`R`$. Its first-column norm $`Q_E(a,c)`$ is a square in $`R`$, since the complementary auxiliary norm is the square of a column sum. In fact $`a`$ is a unit. Otherwise $`c`$ is a unit, and $`a^2+tac+nc^2`$ has valuation exactly one. This cannot be a square modulo $`\pi^e`$, since $`e\ge2`$.

Set $`r=c/a`$, $`w=b/a`$ and $`\Delta=\det A`$. There are at most $`q^s`$ choices of $`\Delta`$. Also $`d=\Delta/a+arw`$, $`\Delta^2=1`$ and $`t\Delta=t`$ in $`R`$, using $`2(e-s)\ge e`$. The two column norm conditions become

```math
 nr^2+tr\in R^2,\qquad tw+n(a^{-2}-1)\in R^2.\tag{RR4}
```

For the second identity, expand

```math
 Q_E(b,d)=a^2w^2(1+tr+nr^2)+t\Delta w+n\Delta^2a^{-2}.
```

The first term is already a square by the first condition.

Each fiber of $`r\mapsto nr^2+tr`$ on $`R`$ has at most $`2q^s`$ elements. Differences $`z`$ of two solutions satisfy $`z(nz+t)=0`$ in $`R`$. If $`v(z)<s-1`$, the product has valuation $`2v(z)+1<e`$, impossible. If $`v(z)>s-1`$, its second factor has valuation $`s`$, so $`z=0`$ modulo $`\pi^{e-s}`$. If $`v(z)=s-1`$, the product condition gives $`z=-t/n`$ modulo $`\pi^{e-s}`$. Thus differences lie in two cosets of $`\pi^{e-s}R`$, each of size $`q^s`$. This includes $`s=1`$ and zero differences.

There are therefore at most $`2q^{k+s}`$ choices for $`r`$. Multiplication by $`t`$ has kernel of size $`q^s`$, so there are at most $`q^{k+s}`$ choices for $`w`$. Including $`a`$ and $`\Delta`$ gives

```math
 \#A\le2(1-q^{-1})q^{e+2k+3s}.\tag{RR5}
```

For each $`A`$, the two column norm identities determine the squares of the column sums of $`C`$. Choose the roots and then the first row freely, obtaining

```math
 \#C\le q^{2e+2h}.\tag{RR6}
```

## 8. The auxiliary saving and the retained upper-right block

The auxiliary polar equation is

```math
 B^{\mathsf T}SB+2D^{\mathsf T}HD=2H.
```

Entries of $`S`$ have valuation at least $`s`$, and $`B`$ is divisible by $`\pi^{e-s}`$. Hence $`D^{\mathsf T}D=I`$ modulo $`\pi^{e-s}`$. Block triangular reduction and RR3 imply $`\det D=1`$ there; both possible determinants of $`g`$ reduce to one. Writing $`a=D_{11}`$, $`b=D_{21}`$, we get

```math
 D_{12}=b,\qquad D_{22}=a\pmod{\pi^{e-s}}.\tag{RR7}
```

Once $`a,b`$ are fixed modulo two, the other two entries have at most $`q^{2s}`$ choices.

The actual first auxiliary norm identity gives $`a^2+3b^2=1`$ modulo $`\pi^{2e-2s}`$. Set $`\sigma=a+b`$. It is a unit and satisfies $`\sigma^2-2\sigma b=1`$ modulo that ideal. Since $`2e-2s\ge e`$, it follows that $`\sigma^2=1`$ modulo two, giving exactly $`q^h`$ possibilities. For each one,

```math
 b=\frac{\sigma^2-1}{2\sigma}\pmod{\pi^{e-2s}}.
```

The numerator is divisible by two. Changing a lift of $`\sigma`$ by $`2u`$ changes its square by a multiple of four, so this quotient is well-defined at the stated precision. There are at most $`q^{2s}`$ choices for $`b`$ modulo two, including the vacuous case $`e=2s`$. Therefore

```math
 \#D\le q^{h+4s}.\tag{RR8}
```

Here $`B`$ is not zero modulo two: all four entries may vary in $`\pi^{e-s}R`$, giving at most $`q^{4s}`$ choices. Retaining this entire block yields

```math
 [K_0:K_0(2)]\le2(1-q^{-1})q^{5e+h+11s}.\tag{RR9}
```

## 9. A deeper congruence kernel fixes the actual line

Put $`\eta=2\pi^{s+1}`$ and suppose $`g=I`$ modulo $`\eta`$. Write $`A=I+\eta A_1`$, $`C=\eta C_1`$ and $`A_1=\begin{pmatrix}p&q_0\\r&u\end{pmatrix}`$. The cross equation and the valuation bound $`S^{-1}\in\pi^{-s}M_2(O)`$ give $`B=0`$ modulo $`\pi^{2e+1}`$.

Norm preservation implies $`B_E(x,A_1x)\in\eta O`$ for every $`x`$. Its three polynomial coefficients give

```math
 2p+tr\in\eta O,\qquad tq_0+2nu\in\eta O,\qquad
 t(p+u)+2(q_0+nr)\in\eta O.
```

Consequently

```math
 v(r)\ge e-s,\qquad v(q_0)\ge e+1-s,\qquad
 v(p+u)\ge\min(e+1,2e+1-2s)\ge e-s.
```

Since $`v(2p)\ge e`$, also $`v(u-p)\ge e-s`$. Thus $`A_1`$ is scalar modulo $`\pi^{e-s}`$, giving

```math
 A=(1+\eta p)I\pmod{\pi^{2e+1}},\qquad
 B=0\pmod{\pi^{2e+1}}.\tag{RR10}
```

This multiplies every binary coordinate by the unit $`1+\eta p`$ modulo $`\pi^{2e+1}O_E\subset4\mathfrak P_E`$. The actual unit cutoff and CT additive constancy show that $`K_0(\pi^{e+s+1})`$ fixes the line of $`\Psi`$. Its sign need not be one. Passing from $`K_0(2)`$ to this subgroup costs at most $`q^{16(s+1)}`$, by counting the sixteen matrix entries.

## 10. Ramified torus images and the complete local bound

The binary norm-one torus still acts through the actual CT character. Its reduction image modulo two has at least $`q^{e-s}`$ elements. For $`y\in O`$ use

```math
 \tau_y=\frac{1+y\theta}{1+y\overline\theta}.
```

The denominator is a unit and $`\tau_y`$ has norm one. A difference of two such fractions is $`(y-y')(\theta-\overline\theta)`$ divided by a unit. The different is generated by $`\theta-\overline\theta`$, with $`E`$-valuation $`\delta=2s`$, so this factor is $`\pi^s`$ times an $`O_E`$-unit. Hence $`\tau_y=\tau_{y'}`$ modulo $`2O_E`$ exactly when $`y=y'`$ modulo $`\pi^{e-s}`$. This proves the count without a smoothness assertion for the ramified integral torus.

The auxiliary torus from Section 4 still fixes its literal indicator and has exactly $`q^h`$ reductions. Its image and the binary image lie in separate diagonal blocks and remain distinct at the deeper kernel level. Dividing RR9 and the deeper-kernel cost by their product gives

```math
 r_\Psi\le2(1-q^{-1})q^{4e+28s+16}
          \le2q^{4e+22\delta},\qquad\delta\le e.\tag{RR11}
```

The last inequality uses $`\delta=2s\ge2`$.

If instead $`\delta>e`$, the literal congruence subgroup $`K_0(\pi^{2e+1})`$ fixes the vector itself because $`\pi^{2e+1}O_E\subset4\mathfrak P_E`$. The crude sixteen-entry count gives

```math
 r_\Psi\le q^{16(2e+1)}\le q^{4e+36\delta}.\tag{RR12}
```

Indeed $`28e+16\le36\delta`$ follows from $`\delta>e`$ and $`\delta\ge2`$. This proves RR1 for every ramified dyadic extension. The constant $`36`$ is generous but uniform. In particular, the crude absolute-depth bound is charged to the relative discriminant only in the regime where that comparison is justified.

## 11. The global rank theorem and the remaining energy problem

At relatively unramified dyadic places use OR10, and at ramified dyadic places use RR1. Outside two and relative ramification, the literal function is the lattice indicator, so the whole lattice stabilizer fixes it. At an odd relatively ramified place, $`K_0(\pi)`$ fixes the vector: the CT modulus is $`\mathfrak P_E`$ and $`\pi O_E\subset\mathfrak P_E`$. The sixteen-entry count gives $`q^{16}\le q^{36\delta}`$ there.

The normalized auxiliary lattice can be fractional above three. All congruences at those places are in an $`O`$-basis of that actual lattice. Its binary summand remains $`O_E`$, and neither the auxiliary indicator nor its support is changed.

Let $`F`$ now be the degree-$`d`$ totally real trace field in the Salem construction, let $`b_2`$ count its dyadic places, and put $`R_E=N_{F/\mathbb Q}(\mathfrak d_{E/F})`$. Tensoring the unchanged local functions gives

```math
 \dim\mathop{\mathrm{span}}K_0\Psi
 \le16^d R_E^{36}2^{b_2}
       \prod_{\substack{v\mid2\\E_v/F_v\text{ unramified}}}(1+q_v^{-1}).
 \tag{RR13}
```

Here $`\sum_{v\mid2}e_vf_v=d`$. At a bounded Mahler ceiling, [RC3](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss) gives $`R_E=\exp(o_B(d))`$, and [LF6](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification) gives $`b_2=o_B(d)`$. For the latter implication, each fixed residue degree contributes $`o_B(d)`$ primes; primes of residue degree greater than $`T`$ number at most $`d/(T+1)`$. First let $`d`$ grow with $`T`$ fixed, then let $`T`$ grow. No restriction on the absolute ramification indices is used. Therefore

```math
 \boxed{\quad\dim\mathop{\mathrm{span}}K_0\Psi
                 \le16^d\exp(o_B(d)).\quad}\tag{RR14}
```

This is the rank factor in the [cyclic orthogonal orbit-frame comparison](quaternary-cyclic-orbit-collar.md). It is not a bound on the actual compressed Rallis energy, the lattice/maximal-order density or their product. Those quantities must remain at the same physical test function, source and measure. The torus covariance and period are unchanged; no global gap follows from RR14 alone.

## Written-proof review

The author wrote and read the complete OR1--OR10 and RR1--RR14 drafts. The coordinating researcher and the independent five-flow researcher each read both complete actual proofs and passed their mathematical reviews, reopening the literal CT/ST interface and the LF6/RC3 global inputs. These checks included the nonreduced square counts, both torus reductions, retained ramified upper-right block, deeper scalar-line kernel, small- and large-relative-discriminant budgets, and the global rank versus energy distinction. No new external local-orbit theorem, numerical certification or formal verification is claimed.

The author read the complete integrated proof, checked its local dependency links and passed the scoped Markdown, delimiter, control-byte and EOF checks. The coordinating researcher and independent five-flow researcher each read the complete saved proof and all three navigation diffs and passed the final package. The rank-only scope and the separate energy and density obligations remain explicit.
