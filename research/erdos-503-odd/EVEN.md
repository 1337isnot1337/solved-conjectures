# A candidate bound for dimensions congruent to two modulo eight

**Research draft, 25 December 2026.** This is a proposed extension of the odd-dimensional argument at https://github.com/1337isnot1337/solved-conjectures/blob/ecb6404c496d721290c48762568ba06a49cad061/research/erdos-503-odd/README.md. The even-dimensional proof still needs independent review. It would give three more values for https://www.erdosproblems.com/503.

**Proposed theorem.** Let $`d=8s+2`$ with $`s\ge1`$ and $`B=d(d+1)/2`$. A set in $`\mathbb R^d`$ with squared distances in $`\{4,6\}`$ between distinct points has at most $`B+1`$ points.

## The space of quadratic relations

Suppose there are $`N=B+2`$ points, passing to a subset if necessary. Put $`m=d/2`$ and $`p=\binom d2`$. Use the lattice of differences as in Lee and Yu, https://arxiv.org/abs/2612.35306, Theorem 2.4. Its rank $`r`$ and binary Gram rank $`t`$ satisfy

```math
p-d=N-2(d+1)\le N-2(r+1)\le\binom t2.
```

As $`t`$ is even and $`\binom{d-2}2\lt p-d`$, we have $`r=t=d`$. Translate one point to zero. Choose lattice coordinates $`x_i`$ with even integral Gram matrix $`G`$ reducing to $`J`$, a direct sum of $`m`$ exchange blocks. Here even means the diagonal is even. Write $`y_i=x_i\bmod2`$ and $`q_i=x_i^{\mathsf T}Gx_i/2`$. The augmented columns $`(1,x_i)`$ generate $`\mathbb Z^{d+1}`$.

Work over $`\mathbb F_2`$. Let $`U`$ be the space of words $`(\alpha+b^{\mathsf T}y_i)_i`$ and $`W=U^\perp`$ for the dot product. Define

```math
T:W\longrightarrow V,\quad T(w)=\sum_i w_i y_i y_i^{\mathsf T},
\qquad K=\ker T,\quad L=T(W),
```

where $`V`$ is the $`p`$-dimensional space of alternating matrices. Put $`k=\dim K`$. Since $`\dim W=p+1`$, we have $`k\ge1`$.

Use the binary quadratic form $`Q`$ of Lopez, https://github.com/Javilop/erdos-503-isosceles/blob/285cd1213bbd1e37275da950b72650414719cc3d/paper.tex. With $`S_{ij}`$ the elementary alternating matrices, its values are $`Q(S_{ij})=J_{ij}`$. Set $`\ell(A)=\sum_{j=1}^m A_{2j-1,2j}`$. Its polar form is $`P=P_0+\ell\otimes\ell`$, with

```math
P_0(A,C)=\sum_{i\lt j}(JAJ)_{ij} C_{ij}.
```

The parity identity is $`\mathop{\mathrm{wt}}(w)/2\equiv Q(T(w))\pmod2`$ on $`W`$. Only the identity is needed here. It follows by lifting $`w`$ to integral coefficients of zero sum and zero first moment, possible by augmented generation, and applying the even-diagonal parity calculation of Lopez to their second moment. In particular it does not require odd dimension. Polarization gives $`w\cdot w'=P(T(w),T(w'))`$, so $`K\subset W^\perp=U`$. Write each $`f\in K`$ as $`f_i=\alpha_f+b_f^{\mathsf T}y_i`$ and put $`u_f=Jb_f`$. Since $`N`$ is odd, $`\mathbf1\notin W`$, so $`f\mapsto u_f`$ is injective.

Let $`D=L^{\perp P_0}`$. As $`P_0`$ is nonsingular, $`\dim D=k-1`$. For a column $`l`$ let $`g_l=(l^{\mathsf T}y_i)_i`$. Products of words are entrywise. Every $`f\in K`$ annihilates all words of degree at most two, hence $`fg_l\in W`$. Define

```math
A_f(l)=T(fg_l),\qquad
E_f(l)=A_f(l)+u_f\wedge Jl+(u_f^{\mathsf T}l)J,
```

where $`x\wedge y=xy^{\mathsf T}+yx^{\mathsf T}`$. The identities

```math
E_f(l)v=E_f(v)l,\qquad E_f(l)l=0,\qquad
E_f(b_h)=E_h(b_f)\quad(h\in K)
```

follow by expansion. For the second use $`A_f(l)l=T(f)l=0`$ over the binary field. For the third use $`A_f(b_h)=T(fh)`$. They express multilinear symmetries that persist over field extensions, including the alternating identity by the first symmetry.

For $`w\in W`$ we have $`P(A_f(l),T(w))=fg_l\cdot w=b_f^{\mathsf T}T(w)l`$. Since $`P_0(J,C)=\ell(C)`$ and $`\ell(J)=1`$, this gives

```math
E_f(l)+\big(\ell(E_f(l))+u_f^{\mathsf T}l\big)J\in D. \tag{1}
```

Indeed $`\ell(u_f\wedge Jl) = u_f^{\mathsf T}l`$, so $`\ell(E_f(l))=\ell(A_f(l))`$.

## A rank observation

Let $`S\subset V`$ contain all $`E_f(l)`$. Extend scalars to the field of rational functions in the entries of a generic column $`v`$. Set $`\phi_v(f)=E_f(v)`$, $`Z=\ker\phi_v`$, $`F=\mathop{\mathrm{im}}\phi_v`$ and $`a=\dim F`$. Let $`C`$ be the sum of the column spaces of matrices in $`F`$. We have

```math
E_f(l)\in F\quad(f\in Z,\ \text{all }l),\qquad
\dim C\le\dim S-a. \tag{2}
```

For the first statement the pencil $`\phi_v+t\phi_l`$ has rank at most $`a`$ by genericity. In bases giving $`\phi_v`$ an identity block and zeros elsewhere, the coefficient of $`t`$ in the minors bordering that block forces the block of $`\phi_l`$ from $`Z`$ to $`S/F`$ to vanish. For the second, evaluation $`M\mapsto Mv`$ on $`S`$ kills $`F`$, and its image contains $`C`$ by $`E_h(v)l=E_h(l)v`$.

In particular, if $`u_f\in C`$ for all $`f\in Z`$ then $`k-a\le\dim C`$ by injectivity, so $`\dim S\ge k`$.

## When the symplectic matrix is outside D

If $`J\notin D`$, take $`S=D\oplus\langle J\rangle`$, of dimension $`k`$. Let $`\gamma`$ be $`\ell`$ plus the coefficient of $`J`$ in this decomposition. By (1), $`\gamma(E_f(l))=u_f^{\mathsf T}l`$. If $`f\in Z`$ and $`l`$ annihilates $`C`$, then $`E_f(l)=0`$ since $`E_f(l)x=E_f(x)l`$ and $`E_f(x)\in F`$ for every $`x`$. Thus $`u_f\in C`$. Both dimension bounds are equalities and $`C=\{u_f:f\in Z\}`$.

Every $`E_h(v)`$ kills every $`b_f`$ for $`f\in Z`$, since $`E_h(v)b_f=E_h(b_f)v=E_f(v)b_h`$. Hence $`C`$ is totally isotropic for $`J`$. Every alternating matrix with columns in $`C`$ is a sum of wedges of vectors in $`C`$, as seen in a basis adapted to $`C`$. Thus $`\ell`$ vanishes on $`F`$. Genericity gives $`\ell(E_h(l))=0`$ identically. We can now replace $`S`$ by $`S\cap\ker\ell`$ without changing $`F,Z,C`$. This contradicts $`\dim S\ge k`$ because $`\ell(J)=1`$.

## When the symplectic matrix belongs to D

If $`J\in D`$, the word $`q=(q_i\bmod2)_i`$ belongs to $`U`$ since $`q\cdot w=\ell(T(w))`$ for $`w\in W`$. Consequently $`\sum f_i q_i y_i=0`$ and $`\ell(A_f(l))=0`$ for $`f\in K`$. By (1) take $`S=D\cap\ker\ell`$, of dimension $`k-2`$. We will again show $`u_f\in C`$ for $`f\in Z`$.

For binary $`f\in K`$ choose an integral lift $`c`$ satisfying

```math
\sum c_i=0,\qquad \sum c_i x_i=2u,\qquad \sum c_i x_i x_i^{\mathsf T}=2H,
```

where $`u`$ is an integral lift of $`u_f`$. The first two conditions are possible by augmented generation and the third defines integral $`H`$ since $`T(f)=0`$. Make these choices on a binary basis and add the chosen lifts for a general binary word, so $`H_f=H\bmod2`$ depends linearly on $`f`$. Put $`h=\sum c_i q_i=\mathop{\mathrm{tr}}(HG)`$, $`R=\sum c_iq_i x_i`$ and $`j=\sum c_i(q_i^2-5q_i)/2`$. Both $`h`$ and $`R`$ are even. Summing $`(z-2)(z-3)=6\delta_{ij'}`$ for $`z=q_i+q_{j'}-x_i^{\mathsf T}Gx_{j'}`$ against $`c_{j'}`$ and dividing by two gives

```math
3c_i=j+(5-2q_i)x_i^{\mathsf T}Gu-x_i^{\mathsf T}GR
+x_i^{\mathsf T}GHGx_i+hq_i. \tag{3}
```

Modulo two, the linear term from $`Gu`$ already equals $`b_f^{\mathsf T}y_i`$. Thus $`H_f`$ is alternating by affine spanning and invertibility of $`J`$. Further, $`j\equiv\ell(H_f)\pmod2`$. Indeed $`q_i^2`$ modulo four agrees with the square of an integral affine lift of the word $`q`$. Its sum against $`c`$ vanishes modulo four by the moment equations and the even diagonal of $`H`$. Also $`h/2\equiv\ell(H_f)\pmod2`$ by expansion of the trace.

Multiply (3) by $`c_i l^{\mathsf T}x_i`$ for an integral lift of $`l`$, sum and divide by two. The left side modulo two equals $`Q(A_f(l))+u_f^{\mathsf T}l`$. To see this, $`c_i^2\equiv f_i\pmod4`$ using zero-one representatives, and for $`t_i=l^{\mathsf T}x_i`$,

```math
\sum f_i\binom{t_i}2\equiv\sum c_i\binom{t_i}2
=l^{\mathsf T}Hl-l^{\mathsf T}u\equiv l^{\mathsf T}u_f\pmod2.
```

Use $`t_i\equiv(t_i\bmod2)+2\binom{t_i}2\pmod4`$ and the parity identity for $`fg_l`$. The right side reduces to

```math
\ell(H_f)u_f^{\mathsf T}l+l^{\mathsf T}H_f b_f+P_0(H_f,A_f(l)).
```

Here the term from $`-2q_i`$ vanishes since $`f_i b_f^{\mathsf T}y_i=(1+\alpha_f)f_i`$ and $`\sum f_i q_i y_i=0`$. The terms from $`R,h`$ vanish by evenness and the same moment identity. The diagonal of the quadratic term after division by two contributes zero since $`T(f)=0`$, leaving its off-diagonal pairing.

The last display equals $`P_0(H_f,E_f(l))`$. Moreover $`Q(E_f(l))=Q(A_f(l))`$. Indeed $`J`$ is in the radical of $`P`$, $`Q(J)=m(m+1)/2\equiv1\pmod2`$, and $`Q(x\wedge y)=x^{\mathsf T}Jy`$ by expanding the defining formula. The cross term with $`A_f(l)`$ vanishes by $`A_f(l)l=0`$ and $`\ell(A_f(l))=0`$. We obtain

```math
Q(E_f(l))=u_f^{\mathsf T}l+P_0(H_f,E_f(l)). \tag{4}
```

Polarizing in $`f`$ gives $`P_0(H_f,E_g(l))=P_0(H_g,E_f(l))`$, since the left side has zero polar by $`P(A_f(l),A_g(l))=\sum f_i g_i (g_l)_i=0`$. This trilinear identity extends to the rational function field. At $`l=v`$ it says that $`H_f`$ annihilates $`F`$ under $`P_0`$ whenever $`f\in Z`$.

Over the extension field (4) reads

```math
Q(E_f(l))=(u_f^{\mathsf T}l)^2+P_0(H_f,E_f(l^{[2]})),
```

where $`[2]`$ indicates entrywise squaring. Both sides are homogeneous of degree two separately in $`f`$ and $`l`$. Agreement on binary inputs suffices, since a homogeneous quadratic is determined by its values on basis vectors and their pairwise sums. Now if $`f\in Z`$, the last term vanishes by (2). For $`l`$ annihilating $`C`$ we again have $`E_f(l)=0`$, hence $`u_f^{\mathsf T}l=0`$. This puts $`u_f`$ in $`C`$, contradicting $`\dim S=k-2`$. This completes the proposed proof.

## Consequences and review status

For $`d=26,34,42`$ the ratio reduction in the linked odd-dimensional note applies unchanged. At $`B+2`$ points the Larman–Rogers–Seidel theorem, https://doi.org/10.1112/blms/9.3.261, gives squared-distance ratio $`(\kappa-1):\kappa`$. Bu et al., Theorem 1.1 and Proposition 4.1 at https://arxiv.org/abs/2610.40367, exclude $`\kappa=2`$ and $`\kappa\ge4`$ since $`96\lt d(48-d)`$. The proposed theorem excludes $`\kappa=3`$. Neither $`d`$ nor $`d-1`$ is an odd square minus three. Yi, Corollary 1.5 at https://arxiv.org/abs/2611.05421, would therefore give

```math
I(26)=352,\qquad I(34)=596,\qquad I(42)=904.
```

OpenAI Codex agents developed the rank and lift arguments for Cinna Davis. A separate agent checked the numerical reductions and source hypotheses for the three dimensions. The assembled parity proof has not received an independent audit or formal verification. This is partial work on problem 503, with no claim of priority.
