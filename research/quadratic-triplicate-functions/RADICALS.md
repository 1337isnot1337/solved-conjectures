# A test on two copies of the input space

[Problem and hypotheses](README.md) · [Projection theorem](PROOF.md) · [Direct checks](check_radicals.py)

Use the same quadratic 3-to-1 map $`F:V\to W`$ as in the [projection theorem](PROOF.md). Thus $`n=2m\ge6`$, $`Q=2^n=q^2`$, $`F^{-1}(0)=\{0\}`$ and all other nonempty fibres have size three. Let $`B`$ be the binary polar form of $`F`$. A mask is an element of $`W^\vee`$.

For each triple of masks form the scalar quadratic
```math
 H_{a,b,c}(x,y)=aF(x)+bF(y)+cB(x,y).
```

Let $`R_{a,b,c}`$ be the radical of its polar form, and write $`S_{a,b,c}=\sum_{x,y}(-1)^{H_{a,b,c}(x,y)}`$. Define a pair $`(x,y)`$ to **fail** if it lies in one of these radicals with $`H_{a,b,c}(x,y)=1`$. Let $`E_x`$ count such $`y`$ for fixed $`x`$.

**Theorem.** The following conditions are equivalent.

1. The fibres satisfy the triple summation condition, [Budaghyan–Ivkovic–Kaleyski Conjecture 2](https://link.springer.com/content/pdf/10.1007/s12095-022-00587-2.pdf#page=15).
2. $`F(Jx)=F(x)`$ for some linear $`J`$ with $`J^2+J+I=0`$.
3. The sum $`S_{a,b,c}`$ is nonzero for every triple of masks.
4. For some **one** nonzero input $`x`$ we have $`E_x\lt Q/4`$.

In particular if the symmetry is absent, at each nonzero input at least a quarter of all partners fail. Each failing pair has exactly $`Q`$ witnessing mask triples. In terms of the whole spectrum,
```math
 \sum_{a,b,c:\ S_{a,b,c}=0}\lvert R_{a,b,c}\rvert
 =2Q\sum_{x\ne0} E_x.
```
This sum is either zero or at least $`Q^2(Q-1)/2`$. The theorem leaves open which alternatives can occur. The radicals are on the doubled space. The known nonvanishing result for the original components does not by itself give condition 3.

## Counting witnesses

Condition 1 implies 2 by the [local criterion](PROOF.md#from-local-triple-summation-to-a-global-symmetry), and the converse follows by adding orbits. Condition 2 implies 3 since the simultaneous action of $`J`$ preserves each quadratic, so its sum is one modulo three. Squaring a quadratic sign sum and grouping pairs by their difference gives
```math
 S_{a,b,c}^2=Q^2\sum_{z\in R_{a,b,c}}(-1)^{H_{a,b,c}(z)} .
```
The restriction to the radical is linear. Thus a zero sum occurs precisely when half the radical witnesses failure. This gives 3 implies 4.

For every nonzero $`x`$, there is a unique pair $`u_x,u_x+x`$ with the same image. Indeed the total number of distinct pairs within nonzero fibres is $`Q-1`$, and their sums are distinct by APN. Equivalently
```math
 B(x,u_x)=F(x).
```
Choose either member and put $`u_0=0`$. Write $`B_a x`$ for the functional $`v\mapsto aB(x,v)`$. The radical conditions are
```math
 B_a x=B_c y,\qquad B_b y=B_c x .
```
If one of $`x,y`$ vanishes, or if they are equal, these conditions force $`H_{a,b,c}(x,y)=0`$ by the formula for $`F`$. Otherwise the possible $`c`$ are exactly the masks killing $`B(x,y)`$, and then there are two choices each for $`a,b`$. Indeed for fixed $`x\ne0`$ the map $`a\mapsto B_a x`$ has image $`x^\perp`$, since $`B(x,\cdot)`$ has kernel $`\langle x\rangle`$. The value of the quadratic on the pair is then
```math
 c\big(B(y,u_x)+B(x,u_y)\big).
```
Consequently the test is simply
```math
 (x,y)\text{ fails}
 \quad\Longleftrightarrow\quad
 B(y,u_x)+B(x,u_y)\notin\langle B(x,y)\rangle . \tag{1}
```
It is independent of the choices. For a failure, exactly $`Q/4`$ masks $`c`$ work, giving $`Q`$ witnesses. Counting witnesses in both orders gives the asserted spectral identity.

## From a single input to an almost scalar quadratic

Fix $`x\ne0`$ with $`E_x\lt Q/4`$ and write $`u=u_x`$. By (1) the image of $`B(u,\cdot)`$ lies in the image of $`B(x,\cdot)`$. Otherwise at least half the partners fail. Choose a linear $`L`$ with
```math
 B(x,Ly)=B(u,y),\qquad Lx=u+x.
```
The two prescriptions agree at $`x`$. Put $`z=B(x,y)`$ and $`U=B(x,V)`$. The quadratic
```math
 K(z)=F(y)+B(y,Ly)
```
is well defined on $`U`$, since replacing $`y`$ by $`y+x`$ changes the expression by
$`F(x)+B(x,Lx)+B(x,y)+B(y,Lx)+B(x,Ly)=0`$. Its degree is at most two by taking a linear section. For $`y\ne0`$, (1) says the pair passes exactly when
$`Ly+u_y\in\langle x,y\rangle`$, equivalently $`K(z)\in\{0,z\}`$. The same conclusion holds at zero. Thus fewer than a quarter of the inputs of $`K`$ violate this condition.

We prove the following elementary statement in the next section.

**Lemma.** Suppose $`U\subset W`$ is binary of dimension $`d\ge5`$ and $`K:U\to W`$ has degree at most two with $`K(0)=0`$. If $`K(z)\notin\{0,z\}`$ for fewer than $`2^{d-2}`$ inputs, then
```math
 K(z)=\ell(z)z + p\,1_A(z)
```
for some affine binary $`\ell`$. The last term may be absent. If present, $`A`$ is an affine subspace of codimension two missing zero and $`p\in A`$.

## Proof of the lemma

We use the binary minimum weight bound. A nonzero Boolean polynomial function of degree at most $`k\le d`$ has weight at least $`2^{d-k}`$. In case of equality its support is affine. Indeed any nonconstant function has a nonzero first difference of lower degree and of at most twice the original weight, so the bound follows by induction. Equality means any two translates of the support are identical or disjoint. All differences of support points are therefore periods, as required.

The projection of $`K`$ to $`W/U`$ must vanish by the weight bound. If $`K(z)\in\{0,z\}`$ always, write the coordinate functions as $`K_i=z_i\ell_i(z)`$ where $`\ell_i`$ is affine and independent of $`z_i`$. On $`z_i=z_j=1`$ we have $`\ell_i=\ell_j`$. Thus for each $`k`$ the coefficient of $`z_k`$ in $`\ell_i`$ is common to all $`i\ne k`$. Call it $`a_k`$. The same comparison says the constant term of $`\ell_i`$ plus $`a_i`$ is independent of $`i`$, proving the assertion with a single affine $`\ell`$.

In general put $`D(z)=z\wedge K(z)\in\bigwedge^2 U`$. Denote the size of its support by $`e`$ and the dimension of the span $`P`$ of its values by $`r`$. We may suppose $`e>0`$. The $`2^r-1`$ nonzero tests on $`P`$ give Boolean functions of degree at most three. Their weights sum to $`2^{r-1}e`$, hence
```math
 2^{d-2}(1-2^{-r})\le e\lt2^{d-2}. \tag{2}
```
In particular $`r\le d-2`$.

A nonzero decomposable bivector $`s\wedge t`$ determines the plane $`\langle s,t\rangle`$ and conversely, since the field is binary. Two distinct such bivectors add to a decomposable one exactly when their planes meet nontrivially. In the disjoint case their sum has alternating matrix rank four, and in the other case they can be written with a common factor.

Every point counted by $`e`$ lies on the plane of its value. Fix one such value $`v`$. Its plane contains three nonzero points. In each other coset of $`\langle v\rangle`$ in $`P`$, if both bivectors are decomposable their planes both meet the fixed plane, contributing at most four additional points. If only one is decomposable, the contribution is at most three. Thus $`e\le 3+4(2^{r-1}-1)=2^{r+1}-1`$. Combining this with (2) gives $`r\ge d-3`$.

### The case $`r=d-3`$

Here $`e\ge2^{r+1}-2`$. At most one nonzero member of $`P`$ can fail to be decomposable by the same count. If there is exactly one, write it $`v+w`$ for two plane bivectors with disjoint planes. For $`r=2`$ just two planes can occur. Each would have to contain at least four inputs by testing for that value alone, impossible. For $`r\ge3`$ choose $`t`$ independent of $`v,w`$. Its plane must meet both, since $`t+v,t+w`$ are decomposable. In suitable coordinates
```math
 v=e_1\wedge e_2,\quad w=e_3\wedge e_4,\quad t=e_1\wedge e_3.
```
But $`v+w+t`$ also has rank four, a contradiction.

If all nonzero members of $`P`$ are decomposable, their planes either have a common nonzero point or all lie in a single three-dimensional subspace. To see this, take two planes meeting at a point. A third missing that point lies in their three-dimensional sum. Any further plane outside the sum cannot meet all three. In the common-point case the union is contained in a space of dimension $`r+1`$, by factoring out the common point in the wedge products of a basis. Thus in either case the support is in a linear space $`A`$ of dimension $`r+1=d-2`$.

On this space $`D`$ is linear. Indeed any of its coordinates is supported there, so in coordinates adapted to $`A`$ its polynomial is divisible by the two affine factors for membership in $`A`$, leaving degree at most one, and $`D(0)=0`$. A linear map on $`A`$ with $`D(z)\in z\wedge U`$ has the form $`D(z)=z\wedge p`$ for a fixed $`p`$. For a basis $`e_i`$ of $`A`$ write $`D(e_i)=e_i\wedge p_i`$. Testing $`e_i+e_j`$ shows $`p_i+p_j\in\langle e_i,e_j\rangle`$. Hence each coordinate outside the omitted index agrees, giving $`p`$.

We record why this last possibility, with $`p\ne0`$, is impossible on a **linear** space of codimension two. Choose a functional $`b`$ with $`b(p)=1`$. On $`b(z)=0`$ and $`z\ne0`$ the equation
$`z\wedge K(z)=1_A(z)z\wedge p`$ gives $`bK(z)=1_A(z)`$. At zero the two sides differ. This contradicts the minimum weight bound on that hyperplane, since the difference has degree at most two and weight one.

### The case $`r=d-2`$

Equality holds on the left of (2). Each nonzero test has affine support of size $`2^{r-1}`$. Each nonzero value $`w\in P`$ occurs exactly once. Indeed if the value counts omit inputs with $`D=0`$, all nontrivial character sums of these counts are $`e-2^r=-1`$, just as for one copy of every nonzero value. Write $`z_w`$ for that input.

The map $`w\mapsto z_w`$ extends to an affine map on $`P`$. For any affine two-plane of $`P`$ missing zero, express it as an intersection of hyperplanes of the form $`b(w)=1`$. This is possible by replacing equations with zero right side by their sums with one equation with right side one. The corresponding four inputs are the intersection of the affine test supports, hence sum to zero. Consequently for each nonzero $`v`$ the difference $`z_w+z_{w+v}`$ is constant over all allowed pairs, since two distinct such pairs form an affine two-plane missing zero. The differences add by following the steps $`v,v'`$ from any point avoiding zero at all three positions, possible since $`r\ge3`$. This proves the extension and it is injective, since every nonzero step changes the input.

Let $`A`$ be its affine image, with $`z_0`$ the additional point. Every nonzero member of $`P`$ is decomposable. If the planes have no common point, they lie in a three-space. This forces $`r=3`$ and the seven inputs exhaust its nonzero points. Then $`A`$ is linear and $`D`$ is linear on it, excluded by the preceding argument. Otherwise let $`p`$ be a common point. For $`w\ne0`$ we have $`w=z_w\wedge p`$ unless $`z_w=p`$. The affine map $`w\mapsto w+z_w\wedge p`$ on $`P`$ is thus supported on at most two points, including the possible exception at zero. A nonzero affine map has weight at least $`2^{r-1}\ge4`$, so the equation holds everywhere.

We now have $`D(z)=1_A(z)z\wedge p`$. The linear case for $`A`$ is excluded, so $`z_0=p`$ and $`0\notin A`$. Subtract $`p1_A`$ from $`K`$, a quadratic correction that vanishes at zero. The new map takes each $`z`$ into $`\{0,z\}`$. The first part of the proof finishes the lemma.

## Ruling out the correction

Apply the lemma with $`d=n-1`$. Absorb the linear part of $`\ell(B(x,y))`$ into $`L`$ by adding the corresponding multiple of $`x`$ to $`Ly`$. With the resulting linear map $`J`$ we obtain
```math
 F(y)=B(y,Jy)+\epsilon B(x,y)+p\,h(y),
 \qquad \epsilon\in\mathbb F_2.
```
Here $`h`$ is zero or the indicator of an affine space of codimension two missing zero and invariant under translation by $`x`$. In the former case take any nonzero $`p`$. Write $`k`$ for the binary polar form of $`h`$. Polarizing, then setting $`z=Jy`$, gives
```math
 B(Jy,z)+B(y,Jz)=B(y,z)+k(y,z)p,\qquad
 B(y,(J^2+J)y)=k(y,Jy)p. \tag{3}
```

Set $`D=J^2+J`$. We show $`D=0`$ or $`I`$. For $`y\ne0`$ let $`\pi(y)`$ be the nonzero mask killing $`B(y,V)`$. By [Theorem 2 in the source](https://doi.org/10.1007/s12095-022-00587-2), the nonzero masks with a nontrivial radical have radical dimension two. This also follows by squaring the sign sum, since $`F(y)\in B(y,V)`$ and so the component vanishes on its radical. Thus $`\pi`$ takes each such mask three times. Call their set $`N`$ and put $`T=F(V)\setminus\{0\}`$. For $`p\ne0`$, Fourier inversion of the two component sums $`\sigma q`$ off $`N`$ and $`-2\sigma q`$ on $`N`$, away from the principal mask, gives
```math
 3Q1_T(p)=Q-\sigma q-3\sigma q\sum_{a\in N}(-1)^{a(p)},\qquad \sigma=(-1)^m.
```
Hence at least $`Q/2-q`$ nonzero $`y`$ have $`\pi(y)(p)=1`$.

All such $`y`$ lie in $`\ker D\cup\ker(D+I)`$ by (3) and APN. The two kernels meet trivially. If both had dimension at most $`n-2`$, together they would contain at most $`Q/4+2`$ nonzero points, less than $`Q/2-q`$. This count maximizes $`2^i+2^j-2`$ for $`i,j\le n-2`$ and $`i+j\le n`$. If $`D`$ or $`D+I`$ has rank one with image generated by $`v`$, then on the complement of its kernel $`B(y,v)\in\langle p\rangle`$. This complement spans $`V`$, contradicting rank $`n-1`$ for $`B(\cdot,v)`$. Thus one of the two maps vanishes.

If $`D=0`$, the map $`J`$ is a projection. On each of its two eigenspaces the polar form $`B`$ takes values in $`\langle p\rangle`$ by (3). Each has dimension at most two by APN. This contradicts $`n\ge6`$. Therefore $`J^2+J+I=0`$.

By (3) we have $`k(y,Jy)=0`$ identically. Polarizing gives $`k(Jy,z)=k(y,Jz)`$, so the radical of $`k`$ is $`J`$-stable. It contains $`x`$. The function $`h`$ vanishes on that radical, since a codimension-two indicator is the product of two affine functions with independent linear parts, and the common kernel of the linear parts is precisely the radical. Consequently $`h(x)=h(Jx)=0`$. We have
```math
 F(Jx)=(1+\epsilon)B(x,Jx) .
```
The singleton zero fibre forces $`\epsilon=0`$. Now $`B(y,Jy)`$ is unchanged by $`J`$, so $`F(Jy)+F(y)\in\langle p\rangle`$. The [one-bit case of the projection theorem](PROOF.md#input-lines-and-boolean-components) implies full invariance. This proves 4 implies 2.
