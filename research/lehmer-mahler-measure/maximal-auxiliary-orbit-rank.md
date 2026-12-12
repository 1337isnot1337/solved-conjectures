# The maximal auxiliary lattice has a controlled orbit after shrinking its indicator

Retain the binary CT character and replace only the positive auxiliary indicator by $`1_{2O_A}`$, where $`A=F(\sqrt{-3})`$. The resulting single Schwartz function has orbit rank at most $`16^d\exp(o_B(d))`$ under the stabilizer of $`M=O_E\perp O_A`$, including every relatively ramified dyadic place.

This changes the auxiliary finite support. Its new source, adjunction, period and norm must be constructed for that support before using this rank in a global energy comparison. This note does not assert that the old Rallis energy is unchanged, or bound the arithmetic density of the larger lattice stabilizer.

Use the [literal CT5--CT7 binary function](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector) and the [OR/RR kernel and torus calculations](dyadic-orbit-rank.md). The global product uses the same [LF6 residue-degree estimate](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification) and [RC3 relative-discriminant bound](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss).

## 1. The new auxiliary support and its unchanged binary factor

Locally let $`F/\mathbb Q_2`$ have ring $`O`$, uniformizer $`\pi`$, residue cardinality $`q`$ and $`e=v_F(2)`$. Let $`E/F`$ be quadratic etale and put $`A=F(\sqrt{-3})`$, allowing the split algebra. The latter is unramified or split at every dyadic place. Define

```math
 M=O_E\perp O_A,\qquad Q=N_{E/F}+N_{A/F},\qquad
 K_M=O(Q,F)\cap GL_O(M).
```

The full orthogonal compact bounds the orbit of its special orthogonal subgroup. The new function is

```math
 \Psi^\dagger(x,y)=\phi_E(x)1_{2O_A}(y),\tag{MR1}
```

where $`\phi_E`$ is exactly CT7. At dyadic places it is the actual $`\lambda(x)1_{O_E^\times}(x)`$. There is no condition on $`N_E(x)`$ modulo two and no replacement of $`\lambda`$. The auxiliary coordinate lies in $`O_A`$, not in the old order $`O+2O_A`$.

We prove

```math
 \dim\mathop{\mathrm{span}}K_M\Psi^\dagger\le
 \begin{cases}
 8q^{4e},&E/F\text{ unramified, including split},
 \\2q^{4e+112\delta},&E/F\text{ ramified},
 \end{cases}
 \qquad\delta=v_F(\mathfrak d_{E/F}).\tag{MR2}
```

No experimental rank calculation enters the proof.

## 2. The unramified kernel fixes the literal line

Assume $`E/F`$ is unramified, including split. Both binary norm lattices have unimodular polar matrices $`S_E,S_A`$. Write

```math
 g=\begin{pmatrix}A_0&B\\C&D\end{pmatrix}\in K_M(2),
 \qquad A_0=I+2A_1,\quad C=2C_1.
```

Norm preservation on the first plane gives

```math
 Q_E((I+2A_1)x)-Q_E(x)=-Q_A(2C_1x).
```

Thus $`B_E(x,A_1x)\in2O`$ for every integral $`x`$. Modulo two, the norm-plane polar matrix is a unit multiple of $`\begin{pmatrix}0&1\\1&0\end{pmatrix}`$. Evaluation on the two basis vectors and their sum shows that $`A_1`$ is scalar modulo two, exactly as in OR1. Hence $`A_0=tI`$ modulo four, with $`t\in1+2O`$.

Here $`B`$ need only be divisible by two: a supported auxiliary input already lies in $`2O_A`$, so $`By\in4O_E`$. The binary coordinate after $`g`$ is therefore $`tx`$ modulo $`4O_E`$, and the auxiliary coordinate $`Cx+Dy`$ remains in $`2O_A`$. The inverse has the same properties, so support is preserved in both directions. CT additive constancy and multiplicativity give

```math
 g\Psi^\dagger=\lambda(t)\Psi^\dagger.\tag{MR3}
```

Points outside $`M`$ remain outside $`M`$. Thus $`K_M(2)`$ fixes the line of the actual function. A binary norm-one cutoff is unnecessary.

## 3. The unimodular image count and both full tori

A rank-four quadratic lattice with unimodular polar matrix has isometry group modulo $`\pi`$ of size at most $`2q^6`$. The finite-field count can be made elementary. For the present sum of two etale norm planes, a nonzero isotropic vector exists by surjectivity of their norms. Choose a polar partner and add a multiple of that vector to make the partner isotropic. The complement is a nonsingular binary plane, either split or an anisotropic norm plane.

The number of nonzero isotropic vectors in the split four-space is $`(q-1)(q+1)^2`$; in the nonsplit four-space it is $`(q-1)(q^2+1)`$. Write the form as $`xy+Q_2(z)`$. Each nonzero value of $`Q_2(z)`$ admits $`q-1`$ pairs $`(x,y)`$, whereas a zero admits $`2q-1`$. The split binary form has $`2q-1`$ zeros, and an anisotropic norm plane has one, giving these counts.

For a fixed nonzero isotropic vector $`v`$, there are exactly $`q^2`$ isotropic partners $`w`$ with $`B(v,w)=1`$. There are $`q^3`$ polar partners, and translation by $`av`$ changes their norm by $`a`$. The binary complement has isometry group of size $`2(q-1)`$ or $`2(q+1)`$, from its norm-one multipliers and conjugation. Counting ordered hyperbolic pairs and an isometry of their complement gives

```math
 |O_4^+(q)|=2q^2(q^2-1)^2,\qquad
 |O_4^-(q)|=2q^2(q^4-1),\qquad |O_4^\pm(q)|\le2q^6.
 \tag{MR4}
```

At each subsequent digit the sixteen matrix corrections satisfy ten independent linear conditions. The derivative of the ten quadratic coefficients of $`Q(gx)-Q(x)`$ is $`X\mapsto B(gx,Xx)`$. With $`Y=g^{\mathsf T}SX`$, these are the four diagonal entries of $`Y`$ and its six sums $`Y_{ij}+Y_{ji}`$. Since $`S,g`$ are invertible, this map is onto even in characteristic two. A nonempty lift fiber has $`q^6`$ elements; only this upper bound is needed. Consequently

```math
 [K_M:K_M(2)]\le2q^{6e}.\tag{MR5}
```

The full norm-one tori $`T_E(O),T_A(O)`$ fix the function's line, and the auxiliary one preserves $`2O_A`$. By OR7 their independent reduction images have sizes $`(q+\varepsilon_E)q^{e-1}`$ and $`(q+\varepsilon_A)q^{e-1}`$, each $`\varepsilon=\pm1`$. The actual principal-unit norm lifting applies to both. Their product is at least $`q^{2e}(1-q^{-1})^2`$. Divide MR5 by this subgroup, using the line fixer MR3, to obtain

```math
 \dim\mathop{\mathrm{span}}K_M\Psi^\dagger
 \le\frac{2q^{4e}}{(1-q^{-1})^2}\le8q^{4e}.\tag{MR6}
```

This is a projective-orbit bound. The constant eight is per place, not per absolute local degree.

## 4. Counting actual quadratic isometries with a relative loss

Suppose an integral rank-four quadratic form has polar inverse with entries in $`\pi^{-s}O`$, where $`s\ge1`$. Its actual integral isometry group $`K`$ satisfies, for every positive integer $`n`$,

```math
 [K:K(\pi^n)]\le q^{6n+200s+10}.\tag{MR7}
```

Write the isometry equations as ten integral quadratic polynomials in sixteen matrix entries. At an actual isometry $`g`$, the derivative $`X\mapsto B(gx,Xx)`$ has a right inverse with entries in $`\pi^{-s}O`$: choose upper-triangular $`Y`$ with the prescribed diagonal and pair-sum coefficients, then take $`X=(g^{\mathsf T}S)^{-1}Y`$.

Cauchy--Binet applied to this right inverse shows that some ten-column Jacobian minor has determinant valuation $`d_0\le10s`$. Otherwise every term in the determinant identity for the product would have positive valuation. In each actual congruence class modulo $`\pi^T`$, with $`T=10s+1`$, choose such ten dependent coordinates; the other six are free. The chosen determinant keeps valuation $`d_0`$ throughout that class, because the Jacobian entries depend linearly and integrally on $`g`$ and $`T>d_0`$.

Assume $`n>T`$ and fix the six free coordinates modulo $`\pi^n`$ in one class. For two actual solutions let $`z`$ be their dependent-coordinate difference, with $`v(z)`$ the minimum coordinate valuation. Then $`v(z)\ge T`$. Taylor expansion, absorbing the free-coordinate differences modulo $`\pi^n`$, gives

```math
 J_{\rm dep}z+O(z^2)=0\pmod{\pi^n}.
```

Multiply by the integral adjugate of $`J_{\rm dep}`$. If $`v(z)<n-d_0`$, the linear term has a coordinate of valuation $`d_0+v(z)`$, whereas all remaining terms have valuation at least $`\min(2v(z),n)`$, strictly larger since $`v(z)>d_0`$. This is impossible. Hence $`z=0`$ modulo $`\pi^{n-d_0}`$, giving at most $`q^{10d_0}\le q^{100s}`$ dependent-coordinate possibilities after the free coordinates are fixed.

There are at most $`q^{16T}`$ original classes and $`q^{6(n-T)}`$ choices of free coordinates within each. Their product with the fiber bound is

```math
 q^{16T}q^{6(n-T)}q^{100s}
       =q^{6n+10T+100s}=q^{6n+200s+10}.
```

If $`n\le T`$, the crude sixteen-entry count already satisfies MR7. The proof uses only actual solutions and assumes no integral smoothness.

## 5. The ramified line fixer and the maximal auxiliary torus

Use RR's Eisenstein basis

```math
 Q_E(x,y)=x^2+txy+n_0y^2,\qquad v(n_0)=1,\qquad
 \delta=\min(2v(t),2e+1).
```

If $`\delta\le e`$, put $`\delta=2s`$ and $`v(t)=s`$. Then $`s\ge1`$ and $`2s\le e`$. The binary polar matrix is $`\pi^s`$ times a unimodular matrix, while the auxiliary polar matrix is unimodular. Thus the full polar inverse lies in $`\pi^{-s}M_4(O)`$, as required by MR7.

Set $`m=e+s+1`$. The kernel $`K_M(\pi^m)`$ fixes the line of $`\Psi^\dagger`$. Indeed put $`\eta=2\pi^{s+1}`$, write $`A_0=I+\eta A_1`$, $`C=\eta C_1`$ and $`A_1=\begin{pmatrix}p&q_0\\r&u\end{pmatrix}`$. Norm preservation gives the same three RR10 coefficient conditions:

```math
 2p+tr\in\eta O,\qquad tq_0+2n_0u\in\eta O,\qquad
 t(p+u)+2(q_0+n_0r)\in\eta O.
```

They force $`A_1`$ to be scalar modulo $`\pi^{e-s}`$, so $`A_0`$ is scalar modulo $`\pi^{2e+1}`$. The kernel hypothesis makes $`B`$ divisible by $`\pi^m`$; on inputs in $`2O_A`$, the contribution $`By`$ has valuation at least $`m+e\ge2e+1`$. The auxiliary support and binary unit cutoff are preserved in both directions. Since $`\pi^{2e+1}O_E\subset4\mathfrak P_E`$, CT gives the literal line action. (MR8)

The actual norm-one fractions $`(1+y\theta)/(1+y\overline\theta)`$ from RR give at least $`q^{e-s}`$ binary torus reductions modulo two. The full auxiliary torus gives at least $`(1-q^{-1})q^e`$, rather than the smaller old-order count. These independent images remain distinct at level $`m`$. Applying MR7 there and dividing by their product gives

```math
 \dim\mathop{\mathrm{span}}K_M\Psi^\dagger
 \le(1-q^{-1})^{-1}q^{4e+207s+16}
 \le2q^{4e+112\delta},\qquad\delta\le e.\tag{MR9}
```

The last step uses $`207s+16\le224s=112\delta`$ for $`s\ge1`$.

If $`\delta>e`$, the subgroup $`K_M(\pi^{2e+1})`$ fixes the vector itself: it preserves auxiliary support $`2O_A`$ and changes binary coordinates only by $`4\mathfrak P_E`$. RR's crude comparison then gives

```math
 \dim\mathop{\mathrm{span}}K_M\Psi^\dagger
 \le q^{16(2e+1)}\le q^{4e+36\delta}\le2q^{4e+112\delta}.
 \tag{MR10}
```

This proves MR2 without charging arbitrary absolute depth to a small relative discriminant.

## 6. The global rank theorem and its construction requirements

Let $`F`$ now be the totally real degree-$`d`$ trace field in the Salem construction. Globally use the positive binary auxiliary field $`A=F(\sqrt{-3})`$, its maximal integral norm lattice $`O_A`$ and the new support $`2O_A`$. At an odd place, two is a unit. Outside relative $`E/F`$ ramification the function is the whole $`M`$ indicator and $`K_M`$ fixes it. At an odd relatively ramified place, $`K_M(\pi)`$ fixes it by CT's modulus $`\mathfrak P_E`$, giving rank at most $`q^{16}\le q^{112\delta}`$. Every congruence uses an actual integral basis of $`M`$.

For $`b_2`$ dyadic places and $`R_E=N(\mathfrak d_{E/F})`$, the local bounds yield

```math
 \dim\mathop{\mathrm{span}}K_M\Psi^\dagger
                  \le16^dR_E^{112}8^{b_2}.\tag{MR11}
```

LF6 and RC3 give $`b_2=o_B(d)`$ and $`R_E=\exp(o_B(d))`$ in the bounded-Mahler Salem family, exactly as in RR13--RR14. Therefore

```math
 \boxed{\quad\dim\mathop{\mathrm{span}}K_M\Psi^\dagger
                    \le16^d\exp(o_B(d)).\quad}\tag{MR12}
```

This concerns the single binary-character times auxiliary-indicator function in MR1. It is not a bound for every vector in a full discriminant module, and no modular type dimension is multiplied in.

The auxiliary support has changed. Its norm, theta multiplier, source adjunction, compact period and probability operator must be constructed for this support before applying MR12 in a period/energy comparison. Those identities are not inferred by analogy. Neither the arithmetic density of $`K_M`$ nor any actual Rallis energy is bounded here, and no Mahler or Salem gap is claimed.

## Written-proof review

The author read the complete MR1--MR12 draft against the actual CT interface and the OR/RR torus and kernel calculations. The coordinating researcher and the independent five-flow and tensor researchers each read the whole proof and passed their mathematical reviews, including the finite quadratic-group count, ten-equation right inverse, determinant-minor selection, actual-solution fiber estimate and all relative-discriminant exponents. The source change and separate construction requirements remained explicit. No numerical experiment is used as proof evidence and no new external theorem or formal verification is claimed.

The author and the coordinating, five-flow and tensor reviewers read the complete saved proof and passed it, including the actual dependency interfaces and changed-support qualifications. The author also checked local links, scoped Markdown, delimiters, controls and EOF. Repository rendering and Markdown checks are recorded separately.
