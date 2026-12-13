# Certificate for a clique and a split block

Allow nonnegative real block masses $`p,x,y,z`$ of sum 1 with

```math
p\ge2x,\qquad y\ge 2x .
```

Use $`0<\beta\le7/50`$, $`d=4-\beta`$, and write $`D`$ for the diagonal matrix of the masses. Let $`s`$ denote the spectral spread of

```math
D^{1/2}(J-\beta H)D^{1/2},\qquad
H=\begin{pmatrix}
1&0&0&0
\\ 0&1&1&0
\\ 0&1&0&0
\\ 0&0&0&0
\end{pmatrix}.
```

**Lemma.** We have $`s^2\le4/d-\beta x^2`$.

The proof is a small polynomial certificate. The [verifier](check_split.py) uses Python integers and the standard library. Run `python3 -I -B check_split.py`. The details below specify the polynomial, the range covered and the strictness check needed to choose the correct root.

## The gap polynomial

For this proof only, multiply all four masses by $`N=5d`$, retaining their letters. All eigenvalues scale by $`N`$, so the desired upper bound for the squared spread becomes $`W=100d-\beta x^2`$. This number is positive since $`x\le d`$. Write the characteristic polynomial in the new units as $`f(L)=L^4+aL^3+bL^2+cL+e`$. Expanding gives

```math
\begin{aligned}
a&=\beta(p+x)-N,
\\ b&=\beta^2 x(p-y)-\beta p(N-p)-\beta x(N-x-2y),
\\ c&=\beta^2 x((2p+z-\beta p)y-pz),
\\ e&=\beta^3 pxyz .
\end{aligned}
```

For instance these follow by expanding

```math
(L^2+\beta xL-\beta^2 xy)(L^2+(\beta p-p-z)L-\beta pz)
-L(L+\beta p)((x+y)L-\beta xy).
```

For the four roots $`\lambda_i`$ set

```math
P=\prod_{i\lt j}\left(W-(\lambda_i-\lambda_j)^2\right).
```

Here is a derivation of the integer formula for $`P`$. Translate and scale to

```math
256 f((j-a)/4)=j^4+2A j^2+8B j+C,\quad
A=8b-3a^2,\quad B=8c-4ab+a^3,\quad C=256e-64ac+16a^2b-3a^4 .
```

Evaluate this quartic at $`j\pm 2\sqrt W`$. The difference divided by $`16\sqrt W`$ is $`j^3+Uj+V`$ with $`U=A+4W`$, $`V=2B`$. The average, reduced modulo that cubic, is $`Tj^2+H_1j+R`$ with

```math
T=A+20W,\qquad H_1=6B,\qquad R=C+8AW+16W^2 .
```

Multiplication by this remainder modulo the monic cubic has matrix

```math
\begin{pmatrix}
R&-TV&-H_1V
\\ H_1&R-TU&-H_1U-TV
\\ T&H_1&R-TU
\end{pmatrix}.
```

Its determinant is $`65536P`$. Indeed it is the product of the remainders at the three cubic roots, with multiplicities. As a polynomial in $`W`$ it has degree at most six. Every squared difference of two distinct original roots is a zero by using their midpoint in the transformed coordinate. The leading coefficient is $`16(16-20\cdot4)^2=65536`$. This proves the identity for generic roots and hence identically.

## Domains and degrees

At fixed $`\beta`$ the allowed $`(x,p)`$ form the triangle with corners $`(0,0),(0,N),(d,2d)`$. Split its first edge at $`(0,5)`$, the point of equality for a single clique. Parametrize the two triangles by $`i=0,1`$ and $`r,s,v\in[0,1]`$ via

```math
x=rsd,\quad p=5(1-r)+2x+i r(1-s)N,\quad
y=2x+v(N-p-3x),\quad z=N-p-x-y .
```

Here $`s`$ is a parameter, separate from the spread above. At $`\beta=0`$ the roots are $`20,0,0,0`$ and $`W=400`$. At every fixed interior parameter point the matrix varies smoothly near zero, hence the three factors involving the largest eigenvalue are each $`O(\beta)`$ by the spectral norm perturbation bound. Thus the polynomial $`P`$ is divisible by $`\beta^3`$, since the lower coefficients vanish on an open set.

The polynomial $`P/\beta^3`$ has separate degree bounds $`(21,12,12,8)`$ in $`(\beta,r,s,v)`$. Indeed $`P`$ has weighted degree 12 with weights $`(1,2,3,4,2)`$ on $`(a,b,c,e,W)`$. Their degrees in $`r`$ or $`s`$ are at most the corresponding weights and those in $`\beta`$ are at most twice the weights. Their degrees in $`v`$ are at most $`(0,1,2,2,0)`$.

## Exact verification and root choice

The script interpolates on consecutive integer nodes in each variable, starting at 1 for $`\beta`$ and 0 for the others. Evaluations outside the geometric domain are just polynomial evaluations. To check the conversion in one coordinate of degree bound $`m`$ on $`[0,h/k]`$, substitute $`hX/(k(1+X))`$ in each Lagrange basis polynomial and multiply by $`(1+X)^m`$. A factor for a node $`j`$ gives $`-kj+(h-kj)X`$ after clearing its denominator. Divide the coefficient of $`X^l`$ by $`\binom ml`$ to get the Bernstein coefficient. The integer transformation in the script includes the same positive scale $`(m!)^2 k^m`$ for the entire vector. The four axes are transformed from last to first, moving each to the front.

On side 0 subdivide at $`r=1/2`$, then for $`r\ge1/2`$ also at $`s=1/2`$. Side 1 needs no subdivision. Midpoint subdivision uses the de Casteljau recursion with a common positive scale. In each of the resulting four boxes all 33,462 coefficients are nonnegative. To check strict positivity at interior points **including the cuts**, the script checks a positive coefficient with the following local Bernstein indices for $`(r,s)`$.

| Side and box | Indices |
| --- | --- |
| 0, lower half in $`r`$ | $`(12,0)`$ |
| 0, upper half in $`r`$, lower half in $`s`$ | $`(0,12)`$ |
| 0, upper half in both | $`(0,0)`$ |
| 1, whole | $`(12,0)`$ |

All corresponding basis functions are positive in their open boxes and also on their internal cuts away from the boundary of the original cube. This proves $`P>0`$ throughout the open domain on each side. At $`r=1,s=0`$, the matrix is either $`J`$ or $`(1-\beta)J`$ in the weighted sense, so the largest squared gap is at most $`N^2<W`$. By continuity there are interior points with this strict inequality. By connectedness, the largest squared gap stays below $`W`$ throughout each open domain, as equality would force $`P=0`$. Continuity covers the boundary and proves the lemma.
