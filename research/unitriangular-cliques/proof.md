# Noncommuting sets in upper unitriangular groups

Fix $`n\ge5`$ and a prime power $`q`$. Let $`\omega_n(q)`$ be the maximum size of a pairwise noncommuting subset of $`U_n(q)`$, the upper unitriangular group over $`\mathbb F_q`$. Set

```math
 N=\binom n2,\qquad M=\binom{n-1}2=N-n+1.
```

Let $`\mu(q)`$ be the largest size of a partial ovoid in the symplectic quadrangle $`W(3,q)`$. In vector language we choose one-dimensional subspaces of a symplectic four-space, no two of which are orthogonal. Write $`\delta(q)=q^2+1-\mu(q)`$.

**Theorem.** Define

```math
 A=(q-1)^{n-2}q^{M-n+2},\qquad
 B=2(q-1)^{n-3}q^{M-n+2},\qquad
 D=((n-3)q+1)(q-1)^{n-3}q^{M-n-1}.
```

There is a constant $`C_n`$ depending only on $`n`$ such that

```math
 0\le \omega_n(q)-\big(A+B+D(\mu(q)-1)\big)
 \le C_n q^{M-2}.
```

The expression subtracted from $`\omega_n(q)`$ is the **exact** maximum on elements $`I+X`$ for which $`X`$ has nilpotency index $`n`$ or $`n-1`$. In particular,

```math
 \omega_n(q)=q^M+q^{M-1}-(n-3)q^{M-3}\delta(q)+O_n(q^{M-2}).
```

Consequently $`\omega_n(q)\sim q^M`$ through all prime powers, and no single polynomial gives $`\omega_n(q)`$ for all sufficiently large prime powers.

The leading term answers Question 10.9(2) of Anil Kumar and Prajapati, https://arxiv.org/pdf/1601.04133v3#page=28 . The last assertion answers part (1) following Question 53 in https://arxiv.org/pdf/1601.04133v1#page=24 for $`n\ge5`$. The authors treat $`n=4`$ in their revised paper. The question about quasi-polynomials in the revision remains open.

## The regular matrices

We work with strictly upper triangular $`X`$ on $`V=\mathbb F_q^n`$, since $`I+X`$ and $`I+Y`$ commute exactly when $`XY=YX`$. Let $`F_i`$ be the span of the first $`i`$ standard basis vectors. Write $`d`$ for the least positive integer with $`X^d=0`$. In the commuting graph used below, vertices are matrices and two distinct vertices are joined when they commute. We seek independent sets.

Write $`a_i=X_{i,i+1}`$. The only possible nonzero entry of $`X^{n-1}`$ is $`\prod_i a_i`$ in position $`(1,n)`$. Hence there are $`(q-1)^{n-1}q^M`$ matrices of index $`n`$. For any such matrix the commuting endomorphisms are its polynomials, since the value on a cyclic vector determines the endomorphism and any value can be obtained by a polynomial. A polynomial that is strictly upper triangular has zero constant term. Its index is $`n`$ exactly when its linear coefficient is nonzero. These $`(q-1)q^{n-2}`$ polynomials commute with one another. Thus each component on the regular matrices is complete, giving the contribution $`A`$ of Theorem 3.5 in https://arxiv.org/pdf/1601.04133v3#page=7 . A polynomial with zero constant and linear terms has index at most $`\lceil n/2\rceil`$, so no regular matrix commutes with a matrix of index $`n-1`$.

## Two types of index $`n-1`$

Through the interior component calculation, take $`d=n-1`$. Let $`e_{ij}`$ denote standard matrix units. The only possible positions of $`X^{n-2}`$ are $`(1,n-1),(2,n),(1,n)`$. The first two entries are products of consecutive $`a_i`$. The last entry is

```math
 \sum_{i=1}^{n-2} X_{i,i+2}\prod_{j\notin\{i,i+1\}} a_j ,
```

where $`1\le j\le n-1`$. Indeed a path of length $`n-2`$ from 1 to $`n`$ has exactly one step of length two. At least one $`a_i`$ vanishes because $`d\lt n`$.

* In the **boundary case** one of the first two entries is nonzero. Exactly one $`a_i`$ vanishes, at $`i=1`$ or $`n-1`$. There are $`2(q-1)^{n-2}q^M`$ choices of $`X`$.
* In the **interior case** $`X^{n-2}`$ is a nonzero multiple of $`e_{1n}`$. The zero indices form either an interior singleton or an adjacent pair. In each case the displayed sum is a nonzero linear functional of the remaining $`M`$ entries, so $`(q-1)q^{M-1}`$ choices make it nonzero. The number of matrices is therefore

```math
 \big((n-3)(q-1)^{n-2}+(n-2)(q-1)^{n-3}\big)(q-1)q^{M-1}
 =((n-3)q+1)(q-1)^{n-2}q^{M-1}.
```

We will use Jordan coordinates only to describe linear maps. The flag $`F_i`$ continues to refer to the original coordinates. Take a Jordan basis $`v_1,\ldots,v_d,b`$ with $`Xv_j=v_{j-1}`$ for $`j\gt 1`$ and $`Xv_1=Xb=0`$. Denote its dual functionals by $`v_j^*, b^*`$, and put

```math
 P=v_1 b^*,\qquad Q=bv_d^*,\qquad Z=X^{d-1}=v_1v_d^* .
```

Products of a vector and a functional denote rank-one maps. Every nilpotent endomorphism commuting with $`X`$ is of the form

```math
 Y=f(X)+uP+vQ,\qquad f(T)=\sum_{j=1}^{d-1}c_jT^j .
```

In fact the diagonal blocks relative to the chain and the singleton are a polynomial on the chain and a scalar on the singleton. The off-diagonal maps go into the kernel on the chain or kill the image on the chain. In the order $`v_1,b,v_2,\ldots,v_d`$ the resulting matrix is upper triangular, so both diagonal constants must vanish. This also proves that all the displayed choices are nilpotent. We still have to impose strict triangularity in the original flag.

The relations $`XP=PX=XQ=QX=0`$, $`PQ=Z`$ and $`QP=P^2=Q^2=0`$ show that

```math
 Y^{d-1}=c_1^{d-1}Z
```

because $`d-1\ge3`$. Also $`Y^d=0`$. In particular commuting matrices of index $`d`$ always have the same type.

## Boundary components

Suppose the $`(1,n-1)`$ entry of $`Z`$ is nonzero. Then $`\langle v_1\rangle=F_1`$ and $`\ker v_d^*\ne F_{n-1}`$. Now

```math
 \ker v_d^*=\mathop{\mathrm{im}}X+\ker X=\mathop{\mathrm{im}}X+\langle b\rangle,
 \qquad \mathop{\mathrm{im}}X\subseteq F_{n-1}.
```

It follows that $`b\notin F_{n-1}`$. The map $`P`$ is strictly upper triangular, since its image lies in $`F_1`$ and it kills $`F_1`$. The map $`Q`$ takes some vector of $`F_{n-1}`$ outside $`F_{n-1}`$, so its coefficient must vanish. Thus the strictly upper triangular centralizer is commutative and has dimension $`d`$. Reflection across the anti-diagonal, an anti-automorphism preserving commutation, gives the same conclusion for a nonzero $`(2,n)`$ entry.

Each boundary component is complete. Indeed all neighbors of any of its vertices commute with each other, so a shortest path cannot have length two or more. The component size is $`(q-1)q^{d-1}`$, by the condition $`c_1\ne0`$. Division of the boundary count by this size gives $`B`$.

## Interior components

Here $`\langle v_1\rangle=F_1`$ and $`\ker v_d^*=F_{n-1}`$. Both $`P`$ and $`Q`$ are strictly upper triangular, as is $`R=v_1v_{d-1}^*`$. Introduce the space

```math
 L=\langle X,X^2,\ldots,X^{d-1},P,Q,R\rangle .
```

Its dimension is $`d+2`$. Indeed $`P,Q`$ are the off-diagonal blocks, and in the chain block a polynomial with a nonzero entry at $`(1,d-1)`$ has the same entry at $`(2,d)`$, whereas $`R`$ does not. Among the indicated generators only the brackets

```math
 [P,Q]=Z,\qquad [X,R]=-Z
```

and their reverses can be nonzero, where $`[S,T]=ST-TS`$. For $`Y=f(X)+uP+vQ+wR`$ we have

```math
 Y^2=f(X)^2+(uv+c_1w)Z,\qquad Y^j=f(X)^j\quad(j\ge3).
```

Thus the elements of index $`d`$ in $`L`$ are exactly those with $`c_1\ne0`$. Denote this set by $`\mathcal C`$.

**No commuting edge of the index-$`d`$ graph leaves $`\mathcal C`$.** For each $`Y\in\mathcal C`$ the condition $`[Y,T]=0`$ on $`T\in L`$ is a single nonzero linear equation, as $`[Y,R]=-c_1 Z`$. It cuts out a space of dimension $`d+1`$. The Jordan calculation applied to $`Y`$ bounds its entire strictly upper triangular centralizer by $`(d-1)+2=d+1`$. Thus that centralizer lies in $`L`$.

Normalize the coefficient of $`X`$ in each $`Y\in\mathcal C`$ to one by scaling. The coefficients of $`P,Q,R`$ after scaling give a triple $`(u,v,w)`$. The higher powers of $`X`$ do not affect commutation. Two vertices commute precisely when

```math
 w-w'+uv'-vu'=0.
```

Vertices above one triple commute. The graph on triples is connected. The origin is joined to every other point with $`w=0`$. If $`(u,v)\ne(0,0)`$, we can choose $`(u',v')`$ so that $`(u',v',0)`$ satisfies the displayed relation with $`(u,v,w)`$. Finally $`(0,0,w)`$ commutes with $`(1,0,w)`$. It follows that $`\mathcal C`$ is one whole component.

The relation is orthogonality of the points $`(1,u,v,w)`$ for the nondegenerate alternating form

```math
 \langle (s,u,v,w),(s',u',v',w')\rangle=ws'-sw'+uv'-vu'.
```

Any pairwise nonorthogonal set in this chart admits the additional point $`(0,0,0,1)`$. Conversely a largest partial ovoid can be moved by a symplectic change of basis to contain that point, since any nonzero vector can be extended to a symplectic basis. Every remaining point then has nonzero first coordinate. Hence the independence number of the component is exactly $`\mu(q)-1`$.

The component has size $`(q-1)q^{d+1}`$, so the number of interior components is $`D`$. Distinct components impose no commutation restrictions on an independent set. This proves the exact formula for the top two indices.

## Counting smaller indices

It remains to bound an independent set of matrices of index $`d\le n-2`$. Write $`r=\dim\ker X`$. We have $`r\ge2`$. For each fixed $`d`$, the number of matrices in each range is bounded by

```math
 \begin{array}{c|c}
 r=2 & O_n(q^{N-(n-d)})
\\ r\ge3 & O_n(q^{N-(n-d)-1}).
 \end{array}
```

To prove this, build the matrix by adding one column at a time. If the previous leading block is $`S`$ of index $`h`$ and the new column above the diagonal is $`z`$, the new index is $`h`$ or $`h+1`$. It stays $`h`$ precisely when $`S^{h-1}z=0`$. This condition costs at least one dimension. Starting with the zero matrix of size one and index one, there are $`n-d`$ steps with no increase. The number of possible patterns is bounded in terms of $`n`$.

Nullity increases exactly when $`z\in\mathop{\mathrm{im}} S`$, which also forces the index to stay $`h`$. To reach nullity at least three, some step must increase it from two to three. At that step membership in $`\mathop{\mathrm{im}}S`$ costs two dimensions in place of one. Specifying this step costs at most a factor $`n`$ in the count. This proves both bounds.

## Enlarging the commuting families

The zero matrix causes no difficulty. Take $`2\le d\le n-2`$ and fix the nullity $`r`$. For each $`X`$ put $`H=\mathop{\mathrm{im}}X`$, $`K=\ker X`$ and $`E=F_1`$. We will associate to $`X`$ a large set of matrices of the same index and nullity. If two of these sets intersect, their original matrices commute.

Use $`\mathop{\mathrm{Hom}}(V/J,U)`$ to denote the subspace of endomorphisms killing $`J`$ with image in $`U`$. Define $`W_X`$ as follows.

**Case 1.** If $`r=2`$, the two Jordan blocks both have size at least two, because $`d\le n-2`$. Hence $`E\subseteq K\subseteq H\subseteq F_{n-1}`$. Take

```math
 W_X=\mathop{\mathrm{Hom}}(V/H,E)+\mathop{\mathrm{Hom}}(V/F_{n-1},K).
```

The two summands have dimension two and intersect in a line. Every map in the sum kills $`K`$ and has image in $`H`$.

**Case 2.** If $`r\ge3`$ and $`E\subseteq H`$, take $`W_X=\mathop{\mathrm{Hom}}(V/H,E)`$ of dimension $`r`$.

**Case 3.** If $`r\ge3`$ and $`E\not\subseteq H`$, take $`W_X=\mathop{\mathrm{Hom}}(V/(H+K),E)`$. Its dimension is $`\dim(H\cap K)\ge1`$, since $`X^{d-1}\ne0`$ has image in $`H\cap K`$.

In each case these are strictly upper triangular maps, since maps into $`E`$ kill $`E`$ and maps killing $`F_{n-1}`$ have image in $`F_{n-1}`$. They annihilate $`X`$ on both sides and all their pairwise products vanish. Therefore

```math
 L_X=\langle X,X^2,\ldots,X^{d-1}\rangle+W_X
```

is a commuting space. Its dimension is at least $`d+1`$ in case 1 and at least $`d`$ in cases 2 and 3. Indeed the only polynomials in the indicated span killed by $`X`$ are the multiples of $`X^{d-1}`$, and in case 3 even that line intersects $`W_X`$ trivially since $`H\cap E=0`$.

Consider the set $`\mathcal S_X`$ of values

```math
 Y=f(X)+w,\qquad f(T)=c_1T+\cdots+c_{d-1}T^{d-1},
 \qquad c_1\ne0,\quad w\in W_X,\quad \mathop{\mathrm{rank}}Y=n-r.
```

**Size.** All choices of coefficients and $`w`$ have rank at most $`n-r`$. In cases 1 and 2 their image lies in $`H`$. In case 3 they kill $`K`$. Choose a minor of size $`n-r`$ nonzero at $`X`$. In the parameters the product of this minor with $`c_1`$ is a nonzero polynomial of degree at most $`n-r+1`$, by taking $`f(T)=T`$ and $`w=0`$. The fraction of zeros is at most $`(n-r+1)/q`$ by the polynomial root bound over a field. This bound follows by induction on the number of variables, separating the zeros of the leading coefficient in the last variable before applying the univariate root bound.

The unrestricted linear map from the parameters onto $`L_X`$ has constant fiber size, so for $`q\ge 2(n+1)`$ we have $`|\mathcal S_X|\ge q^{\dim L_X}/2`$. Also $`Y^j=f(X)^j`$ for $`j\ge2`$. Thus $`Y`$ has index $`d`$ for $`d\ge3`$, and the same holds for $`d=2`$ by its positive rank and zero square.

**Recovery.** For $`Y\in\mathcal S_X`$, we claim $`W_Y=W_X`$. In case 1 the image and kernel of $`Y`$ are $`H`$ and $`K`$ by containment and rank. In case 2 the image is still $`H`$, which determines the space. In case 3 the kernel remains $`K`$. The image of $`f(X)`$ is $`H`$ since $`f(X)`$ is $`X`$ times an invertible polynomial. Modulo $`E`$ the maps $`Y`$ and $`f(X)`$ agree. It follows that $`\mathop{\mathrm{im}}Y+E=H+E`$ has dimension $`n-r+1`$, so $`E\not\subseteq\mathop{\mathrm{im}}Y`$. Since $`E\subseteq K`$, also $`\mathop{\mathrm{im}}Y+K=H+K`$. This recovers case 3 and its space.

Finally $`L_Y=L_X`$. Indeed $`Y`$ and its powers lie in $`L_X`$. In the other direction, $`f`$ has a composition inverse $`g`$ modulo $`T^d`$ with zero constant term, obtained by solving successively for its coefficients using $`c_1\ne0`$. Thus $`g(Y)=X+g'(0)w`$, recovering $`X`$ in $`L_Y`$. This last space is closed under multiplication by the annihilation relations. Hence two original matrices whose sets contain the same $`Y`$ both lie in the commuting space $`L_Y`$.

For an independent set the sets $`\mathcal S_X`$ are therefore disjoint. With $`r=2`$ we divide the first counting bound by at least $`q^{d+1}/2`$. With $`r\ge3`$ we divide the second by at least $`q^d/2`$. Both contributions are

```math
 O_n(q^{N-n-1})=O_n(q^{M-2}).
```

Summing over the finitely many indices and nullities proves the error bound. Increasing its constant covers the remaining finitely many small fields. A maximum independent set on the top two indices already gives the required lower bound on the entire graph.

## The two highest orders

The affine triples in the interior calculation give $`\mu(q)-1\le q^2`$. Indeed, at fixed $`u`$ the quantity $`w-uv`$ takes distinct values within a pairwise nonorthogonal set. For even $`q`$ equality holds. Choose $`c`$ outside the image of $`x\mapsto x^2+x`$, an additive map with kernel of order two. Use all $`q^2`$ triples

```math
 (u,v,u^2+uv+cv^2).
```

The pairing of two of them is the value of the anisotropic binary quadratic form $`s^2+st+ct^2`$ on the difference of the first two coordinates, hence is nonzero for distinct triples.

Now $`A+B=(q+1)(q-1)^{n-3}q^{M-n+2}`$ and $`D=(n-3)q^{M-3}+O_n(q^{M-4})`$. Substituting $`\mu(q)-1=q^2-\delta(q)`$ and using $`0\le\delta(q)\le q^2`$ proves the expansion and the leading term.

Along even orders $`\omega_n(q)=q^M+q^{M-1}+O_n(q^{M-2})`$. On the other hand, the [superlinear deficiency theorem](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/global-gap.md) gives $`\delta(q)\ge c q^{5/4}`$ for some absolute $`c\gt 0`$ and all sufficiently large odd prime powers. For such orders, after increasing the threshold if necessary,

```math
 \omega_n(q)\le q^M+q^{M-1}-\tfrac12(n-3)c q^{M-7/4}.
```

A polynomial holding eventually on all prime powers would have its first two coefficients fixed by the even orders. Its deviation from $`q^M+q^{M-1}`$ would then be $`O_n(q^{M-2})`$ on the odd orders as well, a contradiction.

The leading term and the component count use only the elementary affine upper bound on $`\mu(q)`$. The superlinear deficiency is needed for this last comparison because a linear deficiency would contribute only at the scale of the error.
