# Prime-power zeros from dense Fourier frames

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

Suppose $`A,B\subseteq\mathbb Z_N`$ have the same positive size $`m`$ and their character matrix $`M=(\exp(2\pi i x y/N))_{x\in A,y\in B}`$ satisfies $`MM^*=mI`$. We call them a spectral pair. For an integer $`d>0`$ put $`\zeta_d=\exp(2\pi i/d)`$. Let $`z_p(B)`$ be the number of exponents $`1\le j\le v_p(N)`$ for which

```math
\sum_{b\in B}\zeta_{p^j}^b=0 .
```

Write $`N=p^n h`$ and $`m=p^v s`$ with $`p\nmid hs`$. We allow $`n=0`$.

**Theorem.** We have $`z_p(A)=z_p(B)=v`$ if either

* $`p`$ is odd and $`h/s\lt2p`$, or
* $`p=2`$ and $`h/s\le3`$.

No divisibility of $`m`$ into $`N`$ is assumed. In particular, if $`N/m=12`$, this gives every prime-power count except possibly the one at $`5`$. At $`2`$ exactly two positions are missing, and at $`3`$ exactly one. This does not rule out a mixed difference using both primes at missing positions. Consequently this argument does not yet give a common tiling complement at reciprocal density $`12`$.

The usual digit packing gives $`p^{n-z_p(B)}\le N/m`$, as in Jiahui Liang's work on high density at <https://doi.org/10.5281/zenodo.24092725>. In particular $`h/s\lt p`$ is already sufficient for the claimed count. We study what happens when one more digit could be missing. The corresponding bound on the number of row repetitions makes a family of translated Fourier frames large enough to detect an integral denominator. At two the natural projection need not be orthogonal, and the endpoint needs an extra reduction modulo two.

## 1. A frame lemma

Let $`H=\mathbb Z_h`$, $`\chi_z(t)=\zeta_h^{zt}`$, $`T\subseteq H`$ nonempty, $`v_z=(\chi_z(t))_{t\in T}`$ and $`0\le w_z\le K`$. Suppose

```math
\sum_{z\in H} w_z v_zv_z^*=mI_T,\qquad 2m>hK.
```

Write $`R=\{z:w_z>0\}`$. Suppose $`P`$ is an orthogonal projection on $`\mathbb C^T`$ and every $`v_z`$ for $`z\in R`$ is an eigenvector of $`P`$. Then each diagonal entry of $`P`$ is an integer divided by $`h`$.

Indeed set $`D_a=\operatorname{diag}(\chi_a(t):t\in T)`$. We have $`D_a v_z=v_{z+a}`$. Hence every translate $`R+a`$ satisfies

```math
\sum_{z\in R+a}v_zv_z^*\ \ge\ (m/K)I_T.
```

The analogous sum over all of $`H`$ is $`hI_T`$. For every two translates, the sum on their intersection dominates $`(2m/K-h)I_T`$. Thus the corresponding vectors span. They are simultaneous eigenvectors of $`D_a P D_a^*`$ and $`D_b P D_b^*`$. These projections therefore commute, for every $`a,b`$. Their sum over $`a\in H`$ has integer spectrum. By character orthogonality that sum is exactly $`h\operatorname{diag}(P)`$, proving the claim.

## 2. The first layer at an odd prime

For $`n\ge1`$ use product coordinates $`\mathbb Z_{p^n}\times H`$, with the unit factors from the Chinese remainder theorem absorbed into the frequency coordinates. The first layer pairs the lowest row digit and the highest column digit. Write the row coordinate as $`i+px`$ and the column coordinate as $`w+p^{n-1}j`$ with $`0\le w\lt p^{n-1}`$. Use the matrix $`M/\sqrt m`$ to identify the two spaces.

The column space at fixed $`w`$ reduces each first row digit selector. Indeed the inner product of two rows with different first digits vanishes separately for every $`w`$. Its vanishing on all columns gives a polynomial vanishing at a primitive root of order $`p^n`$, with coefficients from $`\mathbb Z[\zeta_h]`$. Coprimality gives the full cyclotomic degree, so comparing coefficients at the powers $`w+p^{n-1}j`$ gives equality of the $`p`$ sums before inserting the paired phase. This proves the separate vanishing. The same calculation applies at $`2`$.

Call the layer **passive** when each first row digit selector commutes with every column selector for a fixed $`(w,j)`$. On a passive layer one may change the phase independently on each of these common blocks, since the change acts by a scalar on each joint eigenspace. In particular one can remove both factors $`\zeta_{p^n}^{iw}\zeta_p^{ij}`$. The remaining matrix is a spectral pair in order $`N/p`$ of the original size. Repeated rows or columns are impossible by unitarity.

At an odd prime we use the local decomposition of Zichen Huang at <https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/99515a92b399f7df2a6a86755b27a0926d0ee200/Manuscripts/Blocks.md>. The proof of the part needed here is also given in section 1 of <https://github.com/1337isnot1337/solved-conjectures/blob/51c0b7a96afa6600bb50704b46b655f43bbc330e/research/fuglede-line/dyadic.md>. At fixed $`w`$, the two digit decompositions split into their common intersections and copies of the normalized Fourier matrix of order $`p`$. On an active Fourier copy, erasing the paired phase $`\zeta_p^{ij}`$ changes the normalized Fourier matrix into the all-ones matrix divided by $`\sqrt p`$. Thus on any common reducing summand containing an active copy the squared norm after erasure is at least $`p`$.

Let $`A,B`$ be a spectral pair of size $`m`$ on $`\mathbb Z_{p^n}\times H`$, where $`p`$ is an odd prime with $`p\nmid h`$. Suppose each $`H`$ coordinate of $`A`$ occurs at most $`K`$ times, with $`2m>hK`$. Then the layer has one of the following forms.

* $`B`$ is invariant by its top $`p`$-digit, and restricting each side to a fixed first row and last column digit yields shorter spectral pairs of size $`m/p`$.
* The first layer is entirely passive. We may remove its paired digits at size $`m`$.

Write column labels as $`(w+p^{n-1}j,t)`$. For fixed $`w,t`$, if two digits occur they all do. In fact an absent column is orthogonal to every original column at a different $`w,j`$. Substitute one of the two present witnesses to preserve the order of the difference. If the other column has the same $`w`$, choose a witness with a different digit from that column. Vanishing depends only on the order of the difference by Galois conjugacy. The missing column therefore belongs to the span of the columns at its own $`w,j`$. Appending a unit vector in that span to the orthonormal family at the same label $`(w,j)`$ makes its squared norm two. But this family with the appended column is a restriction of the $`H`$ Fourier matrix with row repetitions at most $`K`$, up to row factors and normalization, so its squared norm is at most $`hK/m\lt2`$.

Each full orbit at fixed $`w,t`$ spans a space invariant under every first row digit selector by inversion in the top column digit. The remaining singleton columns at $`w`$ have distinct $`H`$ labels. On them erasing the paired phase gives squared norm at most $`hK/m\lt2`$ after normalization. There can be no active copy, since it would give squared norm $`p`$ by the decomposition above. The full orbit spaces and their orthogonal complement reduce both sets of selectors, so the decomposition applies on the latter. In particular each group of singleton columns at fixed $`w,j`$ has a selector commuting with every first row digit selector.

If there is a full orbit, the first row digits are equinumerous by orthogonality. Suppose there is also a nonempty singleton group at some fixed $`w,j`$, with $`H`$ set $`T`$. Restricted to this column space a first row digit selector is a projection $`P`$. Its diagonal entries are all $`1/p`$ by flatness. The restricted rows, after scaling and removal of row phases, are exactly the vectors $`v_z`$ above with multiplicities $`w_z`$ the row $`H`$ multiplicities. One can use conjugate characters throughout to view them as column vectors. Their tight frame identity follows from column orthogonality. Each vector is an eigenvector of $`P`$ since the restricted column space reduces the row selector. The frame lemma would give $`h/p`$ integral, contrary to coprimality. Hence there are no singletons in this case. With no full orbits all the parts were passive, as required.

## 3. The binary layer

Let $`H=\mathbb Z_h`$ with $`h`$ odd. Consider an $`m`$-point spectral pair $`A`$,$`B`$ in $`\mathbb Z_{2^n}\times H`$, $`n\ge1`$. Suppose that each $`H`$ label occurs in $`A`$ at most $`K`$ times and

```math
\lambda=\frac{m}{hK}\ge\frac23 .
```

Here $`K`$ is positive, and $`\lambda\le1`$. Then either $`B`$ is invariant by the top binary digit, or the whole first layer is passive. In the latter case the lowest row digit and highest column digit may be removed at the original size.

Write a column as $`(w+2^{n-1}j,t)`$, where $`0\le w\lt2^{n-1}`$, $`j=0,1`$ and $`t\in H`$. Work at fixed $`w`$. By complementary commutation the column space at $`w`$ reduces the first row digit. Each full pair with a common $`t`$ and both $`j`$ also spans a reducing subspace, by adding and subtracting its two columns. We work on the remaining subspace of singleton columns, if nonempty. Label these by their distinct $`t`$ in a set $`T`$ and let $`S`$ be the diagonal sign matrix with entries $`(-1)^j`$.

### Two projections

Let $`P`$ be the projection onto the rows of first digit zero, transported to this singleton column space. Put $`Q=S(I-P)S`$. Use the vectors $`v_z=(\zeta_h^{-zt})_{t\in T}`$. If $`w_z^i`$ is the number of rows with $`H`$ label $`z`$ and first digit $`i`$, and $`w_z=w_z^0+w_z^1`$, the row factors at $`w`$ cancel to give

```math
P=\frac1m\sum_z w_z^0 v_zv_z^*,\qquad
Q=\frac1m\sum_z w_z^1 v_zv_z^*,\qquad
I+C=P+Q\le\lambda^{-1}I.
```

The last bound follows from $`w_z\le K`$ and $`\sum_z v_zv_z^*=hI`$. Since $`SCS=-C`$ we have

```math
\|C\|\le\eta:=\lambda^{-1}-1\le1/2 .
```

In particular the ranges of $`P`$ and $`Q`$ are complementary as vector spaces. Their dimensions sum to $`|T|`$ and a common vector would give eigenvalue two. Let $`E`$ be the projection onto the range of $`P`$ along the range of $`Q`$. It need not be orthogonal. Then

```math
E=P(I+C)^{-1},\qquad E^*=SES .
\tag{1}
```

The first identity follows by multiplying by $`P+Q`$. The second holds since the two ranges are orthogonal for the form with matrix $`S`$. For $`R=\{z:w_z>0\}`$, each $`v_z`$ with $`z\in R`$ is an eigenvector of $`E`$, with eigenvalue one for digit zero and zero for digit one. Both digits cannot occur at $`z`$.

For any $`a\in H`$ consider the translates under conjugation by $`D_a=\operatorname{diag}(\zeta_h^{-at})_{t\in T}`$. These send $`v_z`$ to $`v_{z+a}`$ and commute with $`S`$. Use primes for the translated objects. Thus $`R'=R+a`$, with the multiplicities translated too.

### Why the intersection spans

Let $`F`$ be the span of $`v_z`$ for $`z\in R\cap R'`$, and $`W=F^\perp`$. The restrictions of $`E`$ and $`E'`$ to $`F`$ commute. Also $`W`$ is invariant for $`E^*,(E')^*`$. On $`W`$ we have the quadratic form inequality

```math
\lambda(2I+C+C')\le I ,
\tag{2}
```

since off the intersection the two weights add to at most $`K`$, and the common vectors are orthogonal to $`W`$.

We show that the trace of the compression of $`I+C`$ to $`W`$ is at least $`(1-\eta^2)\dim W`$. Split $`W`$ into the two eigenspaces of $`E^*`$ on $`W`$. If $`x`$ belongs to the eigenspace for one then $`Px=(I+C)x`$, and if it belongs to the eigenspace for zero then $`Qx=(I+C)x`$, by (1) and its complementary formula. In either case the projection identity gives

```math
\langle x,(I+C)x\rangle=\|x\|^2-\|Cx\|^2\ge(1-\eta^2)\|x\|^2.
```

The two eigenspaces are orthogonal for the positive form $`I+C`$, since $`(I+C)E^*=E(I+C)=P`$. Take an ordinary orthonormal basis separately in each eigenspace and concatenate them. Let $`G`$ be the Gram matrix of this basis and $`L`$ the matrix of the form $`I+C`$ on it. Then $`L\ge(1-\eta^2)I`$, and the desired trace is

```math
\operatorname{tr}(G^{-1}L)\ge (1-\eta^2)\operatorname{tr}(G^{-1})
                 \ge (1-\eta^2)\dim W.
```

The last inequality uses $`\operatorname{tr}G=\dim W`$. Equality for nonzero $`W`$ forces $`G=I`$ and $`L=(1-\eta^2)I`$. It also forces $`C^2=\eta^2 I`$ on $`W`$ since $`\eta^2 I-C^2`$ is positive and annihilates every vector of the chosen basis.

The same bound holds for the primed form. If $`W`$ is nonzero, (2) now gives $`2\lambda(1-\eta^2)\le1`$. But $`2\lambda(1-\eta^2)=4-2/\lambda\ge1`$. Hence $`W`$ can be nonzero only at $`\lambda=2/3`$ and all these inequalities are equalities.

### Excluding equality

Suppose $`W`$ is nonzero. We have $`\eta=1/2`$. Equality in (2) implies that for every $`x\in W`$ the function $`z\mapsto v_z^*x`$ is supported only on the two exclusive parts $`R\setminus R'`$ and $`R'\setminus R`$, and there only where the corresponding weight is $`K`$. Indeed the weighted sum giving equality is bounded term by term by the complete frame sum, ignoring the intersection where the function is zero. It follows that (2) is an equality as vectors on $`W`$, so

```math
(C+C')x=-x/2.
\tag{3}
```

The sign $`S`$ sends $`W`$ into $`F`$. In fact it sends the $`-1/2`$ eigenspace of $`C+C'`$ into the $`1/2`$ eigenspace. Since $`E`$ and $`E'`$ commute on $`F`$, (1) implies that $`E^*,(E')^*`$ commute on $`W`$. Choose a common nonzero eigenvector $`x`$ there. By interchanging $`P`$ and $`Q`$ and replacing $`E`$ by $`I-E`$ if necessary, and independently for the primed pair, we may assume $`E^*x=(E')^*x=x`$. These choices preserve (1), the two sums $`I+C,I+C'`$ and the frame identities up to interchanging the colours.

Put

```math
y=(2P-I)x=x+2Cx,\qquad
y'=(2P'-I)x=x+2C'x,\qquad z_0=y-y'.
```

By (3), $`y+y'=x`$. Since $`C^2x=x/4`$, $`Cy=y/2`$. Also $`P y=P x`$. We obtain

```math
E y=\tfrac23 P x,\qquad E x=\tfrac43 P x.
```

For the second equality use $`(I+C)^{-1}x=\tfrac43(I-C)x`$ and $`P Cx=P(P-I)x=0`$. Thus $`E z_0=E(2y-x)=0`$. The same calculation gives $`E' z_0=0`$. By (1), $`S z_0`$ belongs to the zero eigenspaces of both adjoints. Consequently

```math
v_z^* S z_0=0\quad\text{whenever } v_z^* x\ne0 .
\tag{4}
```

Indeed a nonzero value for $`x`$ has $`z`$ in $`R`$ or $`R'`$. The corresponding $`E`$ or $`E'`$ has $`v_z`$ as eigenvector, necessarily for eigenvalue one because the adjoint fixes $`x`$.

All equations specifying $`W`$ and the two chosen eigenspaces of the adjoints are linear over $`\mathbb Q(\zeta_h)`$. Choose $`x`$ over this field, clear denominators, and remove common powers of two so that $`x\in\mathcal O^T`$ and $`x\notin2\mathcal O^T`$, where $`\mathcal O=\mathbb Z[\zeta_h,1/h]`$. This is possible since $`h`$ is odd and the cyclotomic integer ring is free of finite rank over the integers. In the frame sum for $`2Px`$ only terms of full weight $`K`$ can contribute, and the scalar on those terms is $`2K/m=3/h`$. Thus $`y\in\mathcal O^T`$. Since $`z_0=2y-x`$ and $`S\equiv I\bmod2`$, we have

```math
S z_0\equiv x\pmod{2\mathcal O^T}.
```

Equation (4) shows that every $`v_z^*x`$ is in $`2\mathcal O`$, including those already zero. But $`x=h^{-1}\sum_z v_zv_z^*x`$, a contradiction. This proves $`W=0`$.

### Returning to the first layer

It follows that $`E`$ commutes with all its translates. Conjugating shows that the entire translated family commutes. It has a simultaneous eigenspace decomposition since every member is an idempotent. Let $`J_b`$ denote its joint eigenspace projections along the sum of the other joint spaces. The positive definite matrix

```math
D=\sum_b J_b^* J_b
```

is invariant under all $`D_a`$, since those operators permute the joint eigenspaces. It is diagonal because all $`t`$ in $`T`$ are distinct. We have $`E^*D=DE`$ and $`E^*S=SE`$, so $`E`$ commutes with $`D^{-1}S`$. Its positive and negative coordinate subspaces must be invariant. Thus $`E`$ commutes with $`S`$, and is self-adjoint by (1). Therefore $`P=E`$ and $`P`$ commutes with $`S`$.

The singleton columns in each digit now span a space reducing the first row digit selector. On a nonempty such space the selector has diagonal equal to the fraction of rows in its digit, by flatness. The frame lemma of section 1 applies using the same $`H`$ labels and multiplicities, so this fraction times $`h`$ is an integer. If any full pair exists the fraction is $`1/2`$, impossible for odd $`h`$. Hence either all columns belong to full pairs, or all column digit selectors commute with the first row digit. In the second case the phase on the paired digits can be erased, as can the residual row phase depending on the lower column prefix. This gives the asserted dichotomy.

## 4. Proof of the theorem

By cyclotomic divisibility and evaluation at one, $`z_p(B)\le v`$. Suppose we have strict inequality. Then $`v>0`$. At $`n=0`$, $`N/m=(h/s)/p^v\lt2`$, which forces $`m=N`$. Indeed the row differences of a subset of density above one half contain the whole group, so all nonconstant Fourier coefficients of $`B`$ vanish. This contradicts $`p\nmid N`$.

For $`n\ge1`$, over any fixed $`H`$ coordinate, the first differences among the $`p`$-coordinate rows must occur at positions paired with pure zeros of $`B`$. Recording these digits is injective there. Thus every $`H`$ label occurs at most $`K=p^{v-1}`$ times on $`A`$. Now

```math
m/(hK)=ps/h ,
```

strictly above one half in the odd case and at least two thirds in the binary case. The corresponding first-layer result in section 2 or 3 gives two cases.

* If $`B`$ has full orbits in the highest $`p`$-digit, pass to the projection $`B'`$ with a fixed first row digit removed on $`A`$. Each first row digit occurs $`m/p`$ times by column orthogonality on a full orbit. On that digit, summing over complete column orbits reduces each off-diagonal row inner product to $`p`$ times the shorter inner product. We have a spectral pair with parameters $`n-1,v-1,h,s`$. The top zero was present, and the lower ones are unaffected since every projected count was multiplied by $`p`$ in the original. Thus $`z_p(B')=z_p(B)-1\lt v-1`$.
* Otherwise the first layer is passive. Delete its paired digits at the original size, obtaining parameters $`n-1,v,h,s`$. The lower zeros of $`B`$ are precisely the zeros of the projected $`B'`$ and hence $`z_p(B')\le z_p(B)\lt v`$.

Each step reduces $`n`$ and preserves the strict failure and the hypothesis on $`h/s`$, contrary to the base case. Interchange $`A`$ and $`B`$ for the other conclusion.

At reciprocal density $`12`$, the ratio $`h/s`$ is $`3`$ for $`p=2`$, $`4`$ for $`p=3`$ and $`12`$ for all primes $`p\ge5`$. The last ratio is strictly smaller than $`2p`$ when $`p\ge7`$. This proves the stated application.
