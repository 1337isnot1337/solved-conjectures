# Exact contact index from both eigenspaces

Use the [51-site exterior](README.md) and write $`D_*(M)`$ for the product of the nonzero Smith factors of a matrix. Assume the contact matrix $`N=[\mathbf1\;\;R]`$ has rank 44. The two augmented matrices
```math
M_-=\begin{pmatrix}-13&\mathbf1^\mathsf T\\ \mathbf1&3I-F\end{pmatrix},
\qquad
M_+=\begin{pmatrix}174&6\mathbf1^\mathsf T\\ 6\mathbf1&4I+F\end{pmatrix}
```
have ranks 41 and 51 respectively. Define $`\eta`$ as the dimension of the intersection, modulo seven, of the reductions of their **integral** kernels. Thus $`\eta\in\{0,1\}`$. Taking the kernel after reduction could give a different answer.

**Product theorem.** Write $`r`$ for the Seidel rank modulo seven. There are positive integers $`a,b`$ with
```math
D_*(M_-)=45\cdot7^{44-r}a^2,\qquad
D_*(M_+)=384\cdot7^{54-r}b^2 .
```
The contact index $`\delta=[\mathbb Z^{44}:N\mathbb Z^{56}]`$ is exactly
```math
\boxed{\delta=2880\cdot7^{43-r+\eta}\,a b .}
```
In particular the [forced factor](README.md#2-the-forced-lattice-index) is sharp at an exterior if and only if **both** augmented exterior lattices generate their orthogonal complements and $`\eta=0`$. Eliminating the Seidel rank gives
```math
7^{12-2\eta}\delta^2=480\,D_*(M_-)D_*(M_+).
```
The argument does not exclude any rank by itself. Below we give the integer-lattice calculation, a general version of the product formula, and a test using known graphs. The negative factor uses [the corner determinant 45](GLUE.md). The positive factor builds on c9913's calculation using $`4I+F`$ and the determinant 192. Both factors use the paired lattice method of [c9915](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md) and [c9917](https://github.com/1337isnot1337/solved-conjectures/blob/ae4718aa5d428a64011a8cf339e86a211a2738f5/research/conway-99-residual-roots/NONEDGE.md).

## An integer projection formula

For this part let $`A`$ be any connected regular graph with distinct integral restricted eigenvalues $`\theta>\tau`$. Put $`q=\theta-\tau`$. Write $`W`$ for $`w`$ hidden sites and $`Z`$ for the remaining $`z`$ sites, with $`z,w>0`$. Let $`R=A[W,Z]`$. Assume the columns of $`N=[\mathbf1\;\;R]`$ span the hidden real coordinate space. Write $`P=\mathbb Z^{W\cup Z}`$, and use the obvious embedding of $`\mathbb Z^Z`$ in $`P`$ by zeros. Define
```math
U_\lambda=P\cap(\langle\mathbf1\rangle_\mathbb R+E_\lambda),
\qquad V_\lambda=U_\lambda\cap\mathbb Z^Z,\qquad
G_\lambda=\pi_W U_\lambda,
```
where $`E_\lambda`$ is the real eigenspace and $`\pi_W`$ restricts coordinates. Write
```math
g=[P:U_\theta+U_\tau],\quad
i_\lambda=[\mathbb Z^W:G_\lambda],\quad
h=\left\lvert (V_\theta\bmod q)\cap(V_\tau\bmod q)\right\rvert.
```
Both projected lattices contain the contact lattice. Indeed $`(A-\tau I)e_j`$ and $`(A-\theta I)e_j`$ lie respectively in $`U_\theta`$ and $`U_\tau`$, with common restriction $`R_{\cdot j}`$ for $`j\in Z`$. Their difference is $`qe_j`$ for *all* $`j`$. In particular the following indices are finite. We claim
```math
\delta g=i_\theta i_\tau q^{w-1}h.
```

To prove it let $`U=U_\theta+U_\tau`$, $`T=G_\theta\cap G_\tau`$, and $`j_0=[\mathbb Z^W:G_\theta+G_\tau]`$. Projecting $`P/U`$ to the hidden quotient gives
```math
\left\lvert(U\cap\mathbb Z^Z)/q\mathbb Z^Z\right\rvert=q^zj_0/g .
```
Write a vector in $`U\cap\mathbb Z^Z`$ as $`x_\theta-x_\tau`$ with $`x_\lambda\in U_\lambda`$. Its two summands restrict to a common element of $`T`$. Modulo integral constants this yields a well-defined surjection because $`U_\theta\cap U_\tau=\mathbb Z\mathbf1`$. Its kernel is $`V_\theta+V_\tau`$. The image of $`q\mathbb Z^Z`$ is precisely the column span of $`R`$ modulo constants, by the lifts above. Thus
```math
T/N\mathbb Z^{z+1}\ \cong \frac{U\cap\mathbb Z^Z}{V_\theta+V_\tau+q\mathbb Z^Z}.
```
The $`V_\lambda`$ are primitive and their ranks sum to $`z-w+1`$ by subtracting $`2w`$ from $`z+w+1`$. Therefore the denominator modulo $`q`$ has order $`q^{z-w+1}/h`$. Multiplying the resulting order by $`[\mathbb Z^W:T]=i_\theta i_\tau/j_0`$ proves the claim.

For the Conway parameters $`q=7`$, $`w=44`$, $`z=55`$, one has $`g=7^r`$. In fact $`U`$ consists of those integral $`x`$ with $`(A-3I)x`$ constant modulo seven. Necessity follows on both summands. Conversely subtract that constant and divide by seven to obtain the integral vector
```math
y=((A-3I)x-c\mathbf1)/7\in U_{-4}
```
with $`x+y\in U_3`$. The test for constancy is equivalent to the vanishing of $`(I+2A-J)x`$ modulo seven since this latter matrix has zero column sums in that field and 99 is a unit there.

## Identifying the kernel correction on 51 sites

For the full graph let $`K_-=3I-A`$ and $`K_+=4I+A`$. Each satisfies $`K^2=7K+2J`$. An integral $`x`$ supported on $`Z`$ lies in $`V_3`$ exactly when $`K_-x`$ is constant, and in $`V_{-4}`$ exactly when $`K_+x`$ is constant. In both cases the restriction of $`x`$ to the four corners is necessarily constant, say $`t`$. Write $`y=x|_F`$. Then
```math
x\in V_3\ \Longleftrightarrow (3I-F)y=t\mathbf1,\quad\mathbf1^\mathsf T y=-13t,
```
```math
x\in V_{-4}\ \Longleftrightarrow (4I+F)y=6t\mathbf1,\quad\mathbf1^\mathsf T y=29t .
```
Necessity uses the constant equations on $`Z`$ and sums on all 99 sites. For sufficiency let $`d=t`$ or $`6t`$ respectively. The proposed sum $`s=\mathbf1^\mathsf T x`$ is $`-9d`$ or $`11d/2`$. Since $`x`$ is supported on $`Z`$, $`x^\mathsf T K x=ds`$. The square of $`Kx-d\mathbf1`$ is
```math
7ds+2s^2-2d\kappa s+99d^2=0
```
where $`\kappa=-11`$ or 18 is the row sum of $`K`$. This proves sufficiency. In each case $`(-t,y)`$ belongs to the integral kernel of the corresponding augmented matrix, and this gives an isomorphism, also injective on reductions. The two ranks of $`V`$ are $`55-44=11`$ and $`45-44=1`$. This proves the stated ranks of $`M_\pm`$ and $`h=7^\eta`$.

## The projected indices

In the two lattices $`\mathcal K_\pm=P/\ker_{\mathbb Z}K_\pm`$ with forms $`K_\pm`$, write $`e_i`$ for the coordinate classes. Use $`C_\pm`$ for their corner lattices, $`B_\pm`$ for the respective integral orthogonal complements and $`s`$ for the sum of the four corner classes in the lattice in question. Let $`w_\pm=\sum e_i/\kappa`$, so $`(w_\pm,e_i)=1`$. The image of $`U_3`$ in $`\mathcal K_-`$, or of $`U_{-4}`$ in $`\mathcal K_+`$, is exactly the intersection of the corresponding lattice with this rational line.

In $`\mathcal K_-`$ that intersection is generated by $`w_-`$ by the [calculation at the corners](GLUE.md#the-index-forced-by-the-four-corners). Let $`B_-^0`$ be generated by the exterior classes and $`w_--s`$, with Gram matrix $`M_-`$. Taking the quotient of $`P`$ by $`U_3+\mathbb Z^Z`$ gives
```math
i_3=[\mathcal K_-:C_-\oplus B_-^0]=45a,
\qquad a=[B_-:B_-^0].
```
In particular $`D_*(M_-)=45\cdot7^{44-r}a^2`$.

For $`\mathcal K_+`$ we have rank 55 and determinant $`2\cdot7^{54-r}`$. Here are details. The integral column lattice of $`K_+`$ contains $`2\mathbf1`$ from $`K_+(A-3I)=2J`$. It cannot contain $`\mathbf1`$ by the coordinate sum. For integral $`x`$ in the rational column space one has $`K_+x=7x+Jx/9`$, so $`9\mid\mathbf1^\mathsf T x`$ and $`7x`$ belongs to the integral column lattice plus $`\mathbb Z\mathbf1`$. Thus the 2-primary torsion has order two, and the rest has exponent dividing seven. Modulo seven $`K_+=-K_-`$ has rank $`r+1`$, proving the determinant. The line intersection above is generated by $`2w_+`$.

The corner form $`4I+S`$ has determinant 192 and again pairs onto $`\mathbb Z^4`$. Hence $`[\mathcal K_+:C_+\oplus B_+]=192`$ and $`\det B_+=384\cdot7^{54-r}`$. The projection of $`2w_+`$ to the corners is $`s/3`$. Therefore adjoining $`2w_+`$ to the visible sites enlarges the corner projection by a factor of three, while the orthogonal kernel of that projection is
```math
B_+^0=\langle e_i\ (i\in F),\,6w_+-s\rangle .
```
This has Gram matrix $`M_+`$, putting the additional generator first, since $`w_+^2=11/2`$ and $`s^2=24`$. Writing $`b=[B_+:B_+^0]`$ gives $`D_*(M_+)=384\cdot7^{54-r}b^2`$ and
```math
i_{-4}=[\mathcal K_+:\langle e_i\ (i\in Z),\,2w_+\rangle]=64b.
```
Substitution in the integer projection formula proves the product theorem.

If $`T=4I+F`$ is invertible, write $`u=6T^{-1}\mathbf1`$ and $`l`$ for its least denominator. Since $`M_+`$ is singular, $`\mathbf1^\mathsf T u=29`$. The vector $`6w_+-s`$ has exterior coordinates $`u`$, so the index of the exterior classes in $`B_+^0`$ is exactly $`l`$. Thus
```math
\det T=384\cdot7^{54-r}(bl)^2.
```
This separates the denominator in c9913's unaugmented determinant from the index relevant to the contact problem. The augmented proof also covers singular $`T`$.

## A scalar check on the extra factor

Take a primitive generator $`(-t,y)`$ of the integral kernel of $`M_+`$. Then
```math
\eta=1\quad\Longrightarrow\quad y^\mathsf T y\equiv0\pmod7.
```
The converse holds if $`r=42`$ and $`7\nmid a`$.

Indeed let $`x\in V_{-4}`$ be the corresponding vector with value $`t`$ on the square. Put
```math
v=\big([x]+6t w_-\big)/7\in\mathcal K_-^* .
```
Here $`[x]`$ denotes the coordinate class. The dual membership follows because $`K_-x=7x-6t\mathbf1`$. Using $`\sum x_i=33t`$ and $`w_-^2=-9`$ gives
```math
(v,v)=\frac{x^\mathsf T x-18t^2}{7}
     =\frac{y^\mathsf T y-14t^2}{7}.
```
Precisely when $`\eta=1`$ there is an integral $`z`$ supported on $`Z`$ with $`x-7z\in V_3`$. This is equivalent to $`v`$ lying in $`C_-\oplus B_-^0`$. In one direction the class of $`x-7z`$ is $`c w_-`$ with $`c\equiv-6t\pmod7`$, so $`v=[z]+((c+6t)/7)w_-`$. In the reverse direction write $`v=[z]+d w_-`$ with $`z`$ supported on $`Z`$ and $`d`$ integral, then clear seven. This proves necessity. For the converse, an integral squared norm makes the class of $`v`$ isotropic. At rank 42 the discriminant pairing is anisotropic by the [local argument](GLUE.md#a-test-using-just-the-two-smith-factors-before-the-last), so $`v\in\mathcal K_-`$. The visible sublattice contains $`7v`$ and has index $`45a`$ prime to seven. Hence it contains $`v`$ as required.

## Checks

[The integer replay](product.py) needs the same packages as [the comparison checks](comparison.py). Run `python3 product.py`, optionally adding the path to the [Djematene supplement](https://doi.org/10.5281/zenodo.25077279). The program evaluates the **general** projection formula, independently obtaining the contact index, projection indices, splitting index and intersection order. For each restricted eigenvalue form the integer matrix of differences from the first row of $`A-\lambda I`$. Its integral kernel is $`U_\lambda`$. As the hidden projection has full rank, restricting the matrix to visible columns preserves its rational image. The index of the restricted image in the full image is $`i_\lambda`$, hence is the ratio of the two Smith products. The order of the row span modulo $`q`$ equals that of the column span by Smith form. Applied to the difference matrix it gives $`g`$ by the same constant-residue argument with divisor $`q`$. Hermite transformations give primitive bases for both visible kernels.

The check passed for the 110 full-rank cases among 120 seeded tests on square rook graphs of side two through six, with both trivial and nontrivial intersections. For the graph `gamma3_aut864` of order 243 at the square with indices $`(0,1,3,5)`$, it gave
```math
(q,w,\delta,i_\theta,i_\tau,g,h)
=(9,76,10497600,192,75,3^{190},3^{46}).
```
There is no test here on an actual order-99 graph.
