# The companion Kloosterman identity

[Gold-sum proof and rotation lemma](PROOF.md) · [Companion checks](check_companion.py) · [Issue 1821](https://github.com/1337isnot1337/solved-conjectures/issues/1821)

## Statement

Let $`n,k\ge1`$, $`\gcd(n,k)=1`$, $`L=\mathbb F_{2^n}`$, $`Q=2^k`$, and $`\psi(x)=(-1)^{\mathop{\mathrm{Tr}}_{L/\mathbb F_2}(x)}`$. Put $`f_k(1)=0`$, and for $`v\in L^\times`$ other than one set

```math
f_k(v)=\frac{v^Q(v^Q+1)}{(v^Q+v)^{Q+1}}.
```

**Theorem.** For every such $`n,k`$,

```math
\sum_{v\in L^\times}\psi(f_k(v))
 =\sum_{x\in L^\times}\psi(x+1/x).
```

For odd $`n`$ this is [Liu, Harrison and Luo, Conjecture 4](https://arxiv.org/pdf/1309.5674v3#page=4) with their convention at one. Together with the [Gold sum](PROOF.md) this proves both identities in [Helleseth and Li, Open Problem 6](https://arxiv.org/pdf/2407.16072v1#page=19). We include the even case because it also explains what happens when a period matrix is scalar.

## 1. A refinement of the rotation lemma

Use the notation of the [rotation lemma](PROOF.md) with $`m=n\ge3`$, $`q=2`$ and $`B=1`$. Its bijection can also preserve the similarity class of the period matrix $`H(1)`$ over the algebraic closure. In fact in Section 4 of that proof the ordered pair $`f_0,f_{-1}`$ is a $`K[t]`$-basis of the affine ideal $`I`$. It spans by the recurrence, and is independent since the ratio involves $`z\notin K(t)`$. Multiplication by $`z`$ has matrix $`H^{\mathsf t}`$ in that basis. Modulo $`t+1`$ it has matrix $`H(1)^{\mathsf t}`$.

Tensoring with a line bundle leaves this module on the fibre unchanged up to isomorphism. Indeed an invertible module over the finite algebra $`R/(t+1)`$ is free of rank one, since it is free on each Artinian local factor. This argument includes the nonreduced fibre. Thus the rotation bijection preserves the similarity class, in particular the distinction between a scalar matrix and a nonscalar matrix with repeated eigenvalue.

## 2. Two projective coordinates

Let $`F`$ denote squaring, $`\sigma=F^k`$ and $`r=k^{-1}\pmod n`$, chosen in $`1,\ldots,n-1`$. For $`v\ne0,1`$ write

```math
v_i=\sigma^i(v),\qquad e_i=v_i+v_{i+1},\qquad
b_i=\frac{v_i(v_i+1)}{e_{i-1}e_i}.
```

Every $`e_i`$ is nonzero because $`\sigma`$ fixes exactly $`\mathbb F_2`$. The $`b_i`$ are nonzero, $`b_i^2=b_{i+r}`$, and $`f_k(v_i)=b_{i+1}`$. Consequently the trace of $`f_k(v)`$ equals $`\sum_i b_i`$, the coefficient of $`t^{n-2}`$ in the period polynomial $`P`$.

For a fixed labelled sequence $`b`$ satisfying this rotation condition, define the projective transformations

```math
M_i(z)=1+b_i/z,\qquad
H_j=M_{j-1}\cdots M_0,\qquad H_0=1,\qquad H_*=H_n.
```

We take the matrix with rows $`(1,b_i)`$ and $`(1,0)`$ for $`M_i`$. Thus $`H_*`$ is represented by a cyclic rearrangement of the factors of $`H(1)`$, so its representing matrix is similar to $`H(1)`$. Its trace belongs to $`\mathbb F_2`$, and its determinant is one since the product of the $`b_i`$ is nonzero and fixed by squaring.

Put $`u_i=v_i/e_{i-1}`$, $`w_i=(v_i+1)/e_{i-1}`$. They are distinct and satisfy

```math
(u_{i+1},w_{i+1})=(M_i(w_i),M_i(u_i)).
\tag{1}
```

For example $`1+b_i/w_i=1+v_i/e_i=v_{i+1}/e_i`$. Write $`S`$ for interchange of the two entries and let a projective or semilinear transformation act on both coordinates. For an initial pair $`p=(u_0,w_0)`$, the conditions of periodicity and Frobenius descent are exactly

```math
H_*p=S^n p,\qquad Jp=S^r p,\qquad J=H_r^{-1}F .
\tag{2}
```

Indeed the pair at step $`j`$ is $`S^j H_j p`$. Once these two equations hold, (1) gives the periodicity and descent at every index, since $`F M_i F^{-1}=M_{i+r}`$. In particular $`J`$ commutes with $`H_*`$ by cyclic conjugation.

Every distinct projective pair solving (2) gives exactly one admissible $`v`$. To see that no exceptional projective coordinates intervene, if any $`u_i`$ is infinity then all are infinity by descent and transitivity of the shift. Now all $`w_i`$ must be one, contradicting (1). The same excludes infinity among the $`w_i`$. A zero would force an infinity, and a one requires an infinity at the preceding step. Hence all the coordinates are finite and avoid zero and one. Distinctness persists. Recover

```math
v_i=\frac{u_i}{u_i+w_i},\qquad
v_i+v_{i+1}=\frac1{u_{i+1}+w_{i+1}},
```

where the second equality follows by substituting (1). Thus these are exactly the original coordinates, including $`b_i=v_i(v_i+1)/(e_{i-1}e_i)`$. Descent gives $`v_i^2=v_{i+r}`$, hence $`v_0\in L`$ and $`v_i=\sigma^i(v_0)`$. This proves the claimed bijection without identifying the two orders of a pair.

## 3. Counting the pairs

We use one elementary fact. On the projective line over the algebraic closure, the composition of raising to $`2^a`$ with an invertible fractional linear map has precisely $`2^a+1`$ fixed points for $`a\ge1`$. Its homogeneous fixed point equation has degree $`2^a+1`$ and all roots are simple, since the map has derivative zero in local coordinates at a fixed point.

**Odd period.** In this case $`H_*`$ must exchange two distinct points. Conjugating these points to zero and infinity shows that the matrix has trace zero and is nonscalar. Conversely a nonscalar matrix of trace zero and determinant one in characteristic two induces an involution with a unique fixed point $`p_0`$. For such a matrix, take $`w_0=H_*u_0`$. The remaining equation says that $`u_0`$ is fixed by $`H_*^r J`$. There are three fixed points. One is $`p_0`$ since $`J`$ commutes with $`H_*`$. Each of the other two gives a distinct ordered pair satisfying both equations. Thus the number of lifts is two in this case, zero otherwise.

**Even period.** Here $`r`$ is odd. Both entries must be fixed by $`H_*`$, and $`J`$ must interchange them.

* If the matrix is scalar, choose any fixed point of $`J^2`$ that is not fixed by $`J`$, and use its image under $`J`$ as the other entry. There are $`5-3=2`$ choices.
* If it is nonscalar with trace zero, there is only one fixed line and no pair.
* If the trace is one, the characteristic polynomial is $`X^2+X+1`$. Its roots are distinct and squaring interchanges them. The conjugation $`F H_* F^{-1}=H_r H_* H_r^{-1}`$ holds for the actual matrices, so $`J`$ exchanges the corresponding eigenlines. There are exactly two ordered pairs.

In either parity the number of lifts depends only on the similarity class in Section 1. The rotation bijection preserves that class and the polynomial $`P`$. Weighting each sequence by its number of lifts proves that the sum over $`v\ne0,1`$ is independent of $`k`$. The term at one is constant. For $`n=1,2`$ there is only one generator, so independence holds there too.

## 4. Evaluation at the first generator

For $`v\ne0,1`$, $`f_1(v)=1/(v^2+v)`$. The map $`v\mapsto v^2+v`$ is two-to-one onto the trace-zero subspace. Including the term at one yields

```math
\sum_{v\in L^\times}\psi(f_1(v))
 =1+\sum_{y\in L^\times}(1+\psi(y))\psi(1/y)
 =\sum_{y\in L^\times}\psi(y+1/y),
```

since the sum of $`\psi(1/y)`$ over the nonzero elements is $`-1`$. This completes the proof.
