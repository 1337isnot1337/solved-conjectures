# Multiplicity of a fixed eigenvalue in simple graphs

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`\lambda`$ be a totally real algebraic integer of degree $`d>1`$. Write $`E_s(n,\lambda)`$ for the largest multiplicity of $`\lambda`$ as an adjacency eigenvalue of a simple undirected graph on $`n`$ vertices.

**Theorem 1.** For each such $`\lambda`$,
```math
 \lim_{n\to\infty}\frac{E_s(n,\lambda)}{n}=\frac1d.
```

This answers [Bukh’s Conjecture 5](https://arxiv.org/pdf/1508.00145v5#page=7). Bukh proved the result for a *representable* $`\lambda`$, one for which some nonempty symmetric integer matrix has only conjugates of $`\lambda`$ as eigenvalues. As Bukh explains, examples of Dobrowolski and McKee show that some $`\lambda`$ are not representable. We use the following substitute.

**Theorem 2.** For every positive integer $`m`$ there is a symmetric integer matrix of order $`4dm`$ in which $`\lambda`$ has multiplicity at least $`4m-1`$.

If $`\lambda`$ is not representable, this gives the exact maximum at each of these orders. Indeed, in any rational matrix the conjugates have equal algebraic multiplicities, since the characteristic polynomial is rational. This also gives the upper bound in Theorem 1.

The main step is a rank-one correction. Starting with a rational symmetric matrix that can be made integral separately at every prime by orthogonal changes of basis, we perform a single rational change of basis. New denominators may appear. We arrange that at each new prime the nonintegral entries can be removed by subtracting a symmetric matrix of rank one. Then we combine all the corrections into one.

## 1. A rank-one correction

Write $`\mathbb Q_p`$ and $`\mathbb Z_p`$ for the field of $`p`$-adic numbers and its ring of integers. A matrix is *integral at* $`p`$ if its entries lie in $`\mathbb Z_p`$. All orthogonal matrices in this section preserve the standard dot product.

**Lemma 3.** Let $`B`$ be a symmetric rational matrix of order $`N`$. Suppose that at every prime $`p`$ there is an orthogonal $`g_p`$ over $`\mathbb Q_p`$ for which $`g_p B g_p^{\mathsf T}`$ is integral at $`p`$. Then there are a rational orthogonal matrix $`g`$, a rational number $`c`$ and a rational column $`z`$ such that
```math
 gBg^{\mathsf T}-czz^{\mathsf T}
```
is an integer matrix.

**Proof.** A scalar matrix satisfying the hypothesis is already integral, so suppose $`B`$ is nonscalar. Let $`S`$ consist of 2 and the primes dividing the denominators of entries of $`B`$. At each $`p\in S`$ we can assume $`\det g_p=1`$ by negating a row if necessary.

For a column $`v`$ of nonzero norm $`v^{\mathsf T}v`$, put
```math
 R_v=I-\frac{2vv^{\mathsf T}}{v^{\mathsf T}v}.
```
Write each $`g_p`$ as a product of $`2N`$ such reflections. To see this, send its first column $`x`$ to $`e_1`$ by reflecting in $`x-e_1`$ if the norm of that difference is nonzero. Otherwise $`x+e_1`$ has norm 4, so reflect in it and then in $`e_1`$. Continue on the orthogonal complement. The number used is even by the determinant, and pairs of equal reflections give padding. Scale the reflecting columns to have entries in $`\mathbb Z_p`$.

Choose a precision at each $`p\in S`$ such that replacing all the reflecting columns by columns agreeing to that precision still gives a product that makes $`B`$ integral at $`p`$. This is possible by continuity, since the norms are nonzero and $`\mathbb Z_p`$ is open. We now choose integer columns in the order the reflections act, from right to left.

Suppose the current conjugate is $`X`$, initially $`B`$. Let $`T`$ contain the primes outside $`S`$ occurring in the norms of earlier columns, initially none. Thus $`X`$ is integral outside $`S\cup T`$. We want an integer column $`v`$ meeting the prescribed congruences at $`S`$, congruent to $`e_1`$ at each prime in $`T`$, and satisfying
```math
 q\mid v^{\mathsf T}v,\quad q\notin S\cup T
 \quad\Longrightarrow\quad v^{\mathsf T}Xv\in\mathbb Z_q^\times .
 \tag{1}
```

First take a nonzero column $`v_0`$ satisfying just the congruences by the Chinese remainder theorem. Some $`w`$ among the columns $`e_i`$ and $`e_i+e_j`$ for $`i\ne j`$ has a different Rayleigh quotient for $`X`$ from $`v_0`$. Otherwise all diagonal entries would agree and every off-diagonal entry would vanish. In particular $`w,v_0`$ are independent. For $`v(t)=v_0+tw`$ put
```math
 P(t)=v(t)^{\mathsf T}v(t),\qquad
 Q(t)=D v(t)^{\mathsf T}Xv(t),
```
where $`D`$ is a common denominator of $`X`$ supported on $`S\cup T`$. The quadratic $`P`$ has no real zero. It is irreducible over $`\mathbb Q`$, and $`Q`$ is not proportional to it, by comparing the constant and quadratic coefficients. Consequently some integer polynomial combination of $`P,Q`$ is a nonzero integer $`U`$.

Take $`t`$ divisible by the prescribed prime powers at $`S`$ and all primes in $`T`$. For each prime $`q\mid U`$ outside $`S\cup T`$, additionally require $`P(t)\ne0\bmod q`$. This is possible by the Chinese remainder theorem, since $`q\ge3`$ and the leading coefficient of $`P`$ is 1 or 2. Then $`v=v(t)`$ satisfies (1), since a new prime dividing both evaluated polynomials would divide $`U`$.

Conjugate $`X`$ by $`R_v`$ and add the new norm primes outside $`S`$ to $`T`$. At any such new prime $`q`$, write $`b=v^{\mathsf T}Xv`$, $`y=Xv`$, $`P=v^{\mathsf T}v`$. Direct multiplication gives
```math
 R_v X R_v^{\mathsf T}
 =X-\frac{yy^{\mathsf T}}b
   +b\left(\frac{2v}{P}-\frac yb\right)
      \left(\frac{2v}{P}-\frac yb\right)^{\mathsf T}.
 \tag{2}
```
The first two terms together are integral at $`q`$ by (1). Every later reflection is integral there, since its column is congruent to $`e_1`$ modulo $`q`$.

Let $`g`$ be the product obtained and $`A=gBg^{\mathsf T}`$. It is integral at $`S`$ by our choice of precision and outside $`S\cup T`$ by construction. For each $`q\in T`$, (2) and the later reflections give $`c_q,z_q`$ such that $`A-c_q z_q z_q^{\mathsf T}`$ is integral at $`q`$. Approximate these scalars and columns simultaneously by $`c,z`$ integral outside $`T`$, closely enough to preserve these integrality conditions. Indeed, multiply all the targets by a common denominator supported on $`T`$ to make them integral at their respective primes, use the Chinese remainder theorem to any desired precision and divide back. If $`T`$ is empty use $`c=0`$. Now $`A-czz^{\mathsf T}`$ is rational and integral at every prime, proving the lemma. $`\square`$

## 2. A rational model with integral local bases

We give the details of the input to Lemma 3. It also follows from [Elgamal, Lemmas 4, 9 and 11 and Proposition 10](https://arxiv.org/pdf/2612.22046#page=4). We use his choice of a positive form with good reduction at 2 and give a direct change of basis at the odd primes.

Put $`K=\mathbb Q(\lambda)`$, $`R=\mathbb Z[\lambda]`$ with basis $`1,\lambda,\ldots,\lambda^{d-1}`$, and let $`F`$ take the coefficient of the last basis element. The pairing $`F(xy)`$ has determinant $`\pm1`$, since the entries before the antidiagonal vanish and those on it are 1. All pairings of the form $`L(xy)`$ make multiplication by $`\lambda`$ self-adjoint.

We first construct a positive definite pairing $`G`$ of this type, integral on $`R`$, of odd determinant and taking an odd value at some $`(x,x)`$. Over $`R/2R`$, if there is a nonzero nilpotent $`a`$, take a multiple $`z`$ of $`a`$ with $`F(z)=1`$ modulo 2, using nondegeneracy. Then $`u=1+z`$ is a unit with $`F(u)=1`$ modulo 2, since $`d>1`$. Use $`x=1`$ in this case. Otherwise squaring is an injective endomorphism of the finite ring, hence surjective. Take $`u=1`$ and choose $`x`$ with $`F(x^2)=1`$ modulo 2. In either case we have a unit $`u`$ and a vector $`x`$ with $`F(ux^2)=1`$ modulo 2. Lift $`u`$ to $`R`$ and take
```math
 G(x,y)=F(uxy)+2k\mathop{\mathrm{Tr}}_{K/\mathbb Q}(xy).
```
Multiplication by $`u`$ is invertible modulo 2, giving the determinant assertion. The trace pairing is positive definite by total reality, so a sufficiently large positive integer $`k`$ works.

Consider four copies of $`K`$ with the orthogonal sum of these forms and the operator $`M`$ given by multiplication by $`\lambda`$ on each. We verify three facts about bases in this space.

*Over the rationals.* Diagonalize $`G`$ by orthogonalization. Each positive rational diagonal entry $`a`$ appears four times in the sum and is a sum of four rational squares by Lagrange’s theorem after clearing a square denominator. The four-square identity gives a rational matrix $`U`$ with $`U^{\mathsf T}U=aI_4`$ (take multiplication by the corresponding quaternion). This identifies the four copies with the standard dot product. In an orthonormal basis the operator is therefore a symmetric rational matrix $`B_0`$ of order $`4d`$.

*At 2.* Over $`\mathbb Z_2`$ the form $`G`$ can be diagonalized into unit entries. Split off unit lines as long as possible, at least one by construction. If anything remains, it has even norms and unit determinant, so it contains two basis vectors $`e,f`$ with unit pairing. Their plane has unit determinant and splits off orthogonally. Combine that plane with one previously split unit line generated by $`v`$. Now $`v+e`$ has unit norm, and subtracting from $`f`$ its projection on $`v+e`$ gives a vector of unit norm as well. The third line has unit norm by the determinant. Repeat until there are only unit lines.

Each 2-adic unit $`a`$ is a sum of four squares in $`\mathbb Z_2`$. According as $`a`$ is 1, 3, 5 or 7 modulo 8, subtract the squares of $`(0,0,0)`$, $`(1,1,0)`$, $`(2,0,0)`$ or $`(1,1,2)`$. The remainder is 1 modulo 8 and hence a square. Indeed an odd root modulo $`2^r`$ for $`r\ge3`$ can be adjusted by $`2^{r-1}`$ if necessary to solve the congruence modulo $`2^{r+1}`$. Successive roots differ by multiples of $`2^{r-1}`$, so they form a Cauchy sequence whose limit is a square root. The same four-square identity now gives an invertible integral change of basis for each four equal units. Thus $`M`$ has integral entries in an orthonormal basis at 2, since multiplication preserves $`R`$.

*At an odd prime $`p`$.* Choose $`a,b\in\mathbb Z_p`$ with $`a^2+b^2=-1`$. Modulo $`p`$ the sets of squares and of $`-1`$ minus squares have sizes $`(p+1)/2`$, so they meet, and one nonzero coordinate can be lifted by Hensel’s lemma. Hence
```math
 Q=\begin{pmatrix}a&-b\\ b&a\end{pmatrix}
 \qquad\text{satisfies}\qquad Q^{\mathsf T}Q=-I_2.
```
Group the copies in twos. The change
```math
 (x,y)\longmapsto (x+y/2,\ Q(x-y/2))
```
commutes with $`M`$. On the new coordinates the pairing is the sum of two cross pairings $`G(x,y')+G(y,x')`$, by expansion. In each such pair use the given basis of $`R`$ on the first side and its $`G`$-dual on the other. Multiplication has integral entries in both, since its matrix on the dual side is the transpose of its integer matrix on the first side. The Gram matrix consists of $`2d`$ planes with basis $`e,f`$ of norm zero and pairing 1. In each take $`e+f/2,e-f/2`$ to get norms $`1,-1`$. Change the negative lines in pairs by $`Q`$ to get all norms 1. These last changes are invertible over $`\mathbb Z_p`$, so the operator remains integral.

Comparing the rational orthonormal basis with each local one gives the orthogonal conjugators of Lemma 3 for $`B_0`$ and hence for a direct sum of $`m`$ copies. In that sum the eigenspace at $`\lambda`$ has dimension $`4m`$, since multiplication on $`K`$ has the separable minimal polynomial of $`\lambda`$ as its characteristic polynomial. Orthogonal conjugation preserves the dimension, and subtracting $`czz^{\mathsf T}`$ preserves at least the intersection of the eigenspace with $`z^\perp`$. This proves Theorem 2.

## 3. From integer matrices to graphs

Here we use [Bukh’s Lemma 27 and §5.6](https://arxiv.org/pdf/1508.00145v5#page=19). We include the construction for prime orders of the affine plane, which suffice for the limit.

Fix a symmetric integer matrix $`H`$ of order $`N`$ with $`\lambda`$ of multiplicity $`s`$. Let $`q`$ be a prime larger than all absolute entries of $`H`$. On the $`q^2`$ points of the affine plane over $`\mathbb F_q`$ write $`L_i`$ for the matrix indicating that the two points lie on the same line of direction $`i`$, including equal points. Each $`L_i`$ has rank $`q`$ as the sum of the all-ones blocks for the $`q`$ lines. Two distinct points agree in just one of the $`q+1`$ directions.

Replace each entry $`a`$ of $`H`$ by the block
```math
 C_a=
 \begin{cases}
 aI+\sum_{i=1}^{-a}L_i,&a\lt0,
 \\ aI+J-\sum_{i=1}^{a+1}L_i,&a\ge0,
 \end{cases}
```
where $`J`$ is all ones and the directions have a fixed ordering. Each block is symmetric with zero diagonal and entries in $`\{0,1\}`$, so the full matrix is a simple graph adjacency matrix. Each $`C_a-aI`$ has rank at most $`1+(|a|+1)q`$. Summing the block ranks bounds the rank of the difference from $`H\otimes I_{q^2}`$ by $`O_H(q)`$. Thus the graph has $`Nq^2`$ vertices and multiplicity at least $`sq^2-O_H(q)`$.

For any one graph with $`v`$ vertices and multiplicity $`w`$, disjoint copies and isolated vertices give $`E_s(n,\lambda)\ge w\lfloor n/v\rfloor`$. Hence the lower limit of $`E_s(n,\lambda)/n`$ is at least $`w/v`$. Sending $`q`$ to infinity for fixed $`H`$ gives a lower limit at least $`s/N`$. By Theorem 2 this is at least $`(4m-1)/(4dm)`$ for suitable $`H`$ at every $`m`$. Letting $`m`$ grow proves Theorem 1. $`\square`$
