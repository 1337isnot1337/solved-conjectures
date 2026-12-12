# How a short recurrence controls coverage at each reduction

Let $`P`$ be a monic irreducible polynomial of degree $`d`$ with integral coefficients and constant term $`\pm1`$. Fix a complex root $`\alpha`$, a prime $`p`$ and a root $`x`$ of $`P`$ in $`\mathbb F_p`$. For an integer $`q\ge1`$ write $`D_{n,q}(u)`$ for the values of the words $`\sum_{i=0}^{n-1}c_i u^i`$ with $`c_i\in\{-q,\ldots,q\}`$. Put
```math
 S_j(t)=\sum_{i=0}^{j-1}t^i,\qquad
 V_j=\prod_{P(z)=0}S_j(|z|),\qquad M=M(P)=\prod_{P(z)=0}\max(1,|z|).
```
Each complex pair contributes twice. Suppose $`F=A P`$ is a monic integral multiple, $`L=\deg F`$, $`B=\|F\|_1`$ is the sum of the absolute values of its coefficients, and $`n\ge L`$. Then
```math
\begin{aligned}
 (2q)^d V_n\lt p &\quad\Longrightarrow\quad
       |D_{n,q}(x)|=|D_{n,q}(\alpha)|,
 \\ \Delta=q+1-B/2>0,\quad A(x)\ne0,\quad
 \Delta^d M V_n>p(dB)^d V_L &\quad\Longrightarrow\quad
       D_{n,q}(x)=\mathbb F_p .
\end{aligned}                                                        \tag{1}
```
All reductions in (1) use the given prime, including primes dividing the discriminant of $`P`$. The explicit factor $`V_n/V_L`$ retains the dependence on the moduli of the individual roots. Choosing a multiple with small $`B`$ can reduce the size of the digit alphabet. [Earlier covering estimates for power sums and their local quotients](https://github.com/1337isnot1337/solved-conjectures/blob/c2163e2ec5a66574c7a940c52074511bb4a73a89/research/lehmer-mahler-measure/digit-height-for-covering-geometric-powers-and-their-local-quotients.md)

For the first implication, a difference of two words representing distinct elements of $`\mathbb Z[\alpha]`$ has a nonzero integral norm of absolute value at most $`(2q)^dV_n`$. If the words coincide at $`x`$, their difference belongs to an ideal of index $`p`$ in $`\mathbb Z[\alpha]`$. Its principal ideal lies in that ideal, so its norm is divisible by $`p`$.

## An ellipsoid inside the image of the coefficient cube

Use conjugate-symmetric vectors $`b=(b_z)_{P(z)=0}`$, with real entries at real roots, and the Euclidean norm $`(\sum_z|b_z|^2)^{1/2}`$. Take the real polynomials $`W=A U`$ of degree less than $`n`$ and coefficient height at most one. The vectors $`(U(z))_z`$ contain the ellipsoid
```math
 \mathcal E=\left\{b:\sum_z |b_z/r_z|^2\le1\right\},
 \qquad
 r_z=\frac{|P'(z)|\max(1,|z|)}{2\sqrt d\,B}
             \frac{S_n(|z|)}{S_L(|z|)}.                               \tag{2}
```

First consider one block of $`L`$ coefficients. The interpolating polynomial
```math
 W(T)=\sum_{P(z)=0} b_z\,\frac{F(T)}{(T-z)P'(z)}
```
is real, is divisible by $`A`$ and has $`(W/A)(z)=b_z`$. Every coefficient of $`F(T)/(T-z)`$ has absolute value at most $`B/\max(1,|z|)`$. Indeed, writing $`F=\sum_i f_iT^i`$, the coefficient of $`T^i`$ is both $`\sum_{k=i+1}^L f_k z^{k-i-1}`$ and $`-\sum_{k=0}^i f_k z^{k-i-1}`$. The first sum handles $`|z|\le1`$, the second $`|z|>1`$. Cauchy–Schwarz therefore bounds the coefficient height of $`W`$ by
```math
 \sqrt d\,B
 \left(\sum_z\frac{|b_z|^2}{|P'(z)|^2\max(1,|z|)^2}\right)^{1/2}.       \tag{3}
```

For the full word take the consecutive disjoint blocks of length $`L`$ starting at zero and fitting inside the word. Add the block starting at $`n-L`$ if it is not already present. The resulting set $`J`$ of starting positions covers every coefficient at least once and at most twice. In particular $`S_n(t)\le S_L(t)\sum_{j\in J}t^j`$ for $`t>0`$. For a target $`b\in\mathcal E`$ use the target coordinates
```math
 b_z^{(j)}=\frac{(z/|z|)^{-j}b_z}{\sum_{i\in J}|z|^i}
```
in block $`j`$. Their shifted evaluations sum to $`b_z`$. By (2) and (3) each block has coefficient height at most $`1/2`$. Adding the shifted polynomials proves (2).

## Covering a reduction ideal

Let $`O=\mathbb Z[\alpha]`$, $`I=\ker(O\to\mathbb F_p)`$, and let $`I^\vee`$ be its trace dual. For $`y\in I^\vee`$, the ideal property gives $`yI\subseteq O^\vee=P'(\alpha)^{-1}O`$. The trace-dual identity for the power basis follows by Lagrange interpolation, since $`\mathop{\mathrm{Tr}}(f(\alpha)/P'(\alpha))`$ is the coefficient of $`T^{d-1}`$ in the remainder of $`f`$ modulo $`P`$. The pairing on the power basis obtained this way has zeros below degree $`d-1`$ and ones on the antidiagonal, so its determinant is a unit. For $`y\ne0`$ the index formula gives
```math
 1\le[O:P'(\alpha)yI]=p\,|N(P'(\alpha)y)|.
```

Scale the embedding lattice of $`I`$ by the diagonal map $`b_z\mapsto b_z/r_z`$ and denote the result by $`\Lambda`$. Its Euclidean dual is obtained from the conjugated embeddings of $`I^\vee`$ by multiplication by $`r_z`$ at each coordinate. Indeed the Euclidean pairing with a conjugated embedding is the field trace. For every nonzero dual vector, the arithmetic–geometric mean inequality and the index formula yield
```math
 \left(\sum_z r_z^2|y_z|^2\right)^{1/2}
 \ge\sqrt d\left(\prod_z r_z|y_z|\right)^{1/d}
 \ge\frac1{2B}\left(\frac{M V_n}{p V_L}\right)^{1/d}.
```
Banaszczyk's inequality $`\mu_2(\Lambda)\lambda_1(\Lambda^*)\le d/2`$ for Euclidean covering radius and dual minimum now gives
```math
             \mu_2(\Lambda)
             \le dB\left(\frac{pV_L}{M V_n}\right)^{1/d}.              \tag{4}
```
This is the transference bound in the metric of (2). [Banaszczyk, Theorem 2.2](https://doi.org/10.1007/BF01445125)

Under the second hypothesis of (1), (4) is strictly less than $`\Delta`$. Every residue class of $`O/I`$ therefore has a representative $`b\in O`$ inside the open ellipsoid $`\Delta\mathcal E`$. Scaling (2) gives a real word $`W=A U`$ of coefficient height strictly less than $`\Delta`$ with $`U(\alpha)=b`$ at the chosen embedding and the corresponding values at every conjugate. Write $`b=B_0(\alpha)`$ with $`B_0\in\mathbb Z[T]`$ of degree less than $`d`$. Since $`U-B_0`$ vanishes at every root of $`P`$, there is a real polynomial $`C`$ with $`A B_0-W=F C`$, where $`C=0`$ or $`\deg C<n-L`$. Round the coefficients of $`C`$ to integers to get $`C_0`$. The integral word $`A B_0-F C_0`$ has degree less than $`n`$ and coefficient height strictly less than $`\Delta+B/2=q+1`$. Its integer coefficients consequently have absolute value at most $`q`$. It represents $`A(x)B_0(x)`$ at $`x`$. Multiplication by $`A(x)\ne0`$ permutes the field, proving (1).

## Signed trinomials and binary support

Let $`F=T^L+\varepsilon T^a+\eta`$ with $`0<a<L`$ and $`\varepsilon,\eta\in\{-1,1\}`$. Put $`g=\gcd(a,L)`$. If $`F(x)=0`$ and $`\mathop{\mathrm{ord}}_p(x)>6g`$, then $`F`$ has a unique monic noncyclotomic factor $`P`$, and $`P(x)=0`$. In fact each complex root $`z`$ on the unit circle gives three unit vectors that sum to zero. Their ratios are cube roots of unity, so $`z^{6a}=z^{6L}=1`$, hence $`z^{6g}=1`$. Furthermore $`F`$ is squarefree in characteristic zero. A repeated root would satisfy both $`|z|^{L-a}=a/L<1`$ by the derivative equation and $`|z|^a=L/(L-a)>1`$ by substitution in $`F`$. Ljunggren's theorem gives at most one noncyclotomic factor. The product of all the cyclotomic factors consequently divides $`T^{6g}-1`$ in $`\mathbb Z[T]`$ and cannot vanish at $`x`$. This proves existence of $`P`$ and $`A(x)\ne0`$ for $`A=F/P`$ at every such prime. [Ljunggren, Theorem 3](https://tidsskrift.dk/math/article/view/10593) · [Native binary growth and injectivity at finite primes](why-signed-trinomials-attain-the-mahler-rate-for-binary-sums.md)

Take $`q=1`$. Then $`B=3`$ and $`\Delta=1/2`$. Write $`H=\ln M(P)`$ and $`d=\deg P`$. The inequalities $`V_n\ge M^{n-1}`$ and $`V_L\le L^dM^{L-1}`$ in (1) show that at every such prime and every $`n\ge L`$,
```math
 (n-L+1)H>\ln p+d\ln(6dL)
 \quad\Longrightarrow\quad
 D_{n,1}(x)=\mathbb F_p,\qquad |S_n(x)|\ge p^{\log_3 2},               \tag{5}
```
where $`S_n(x)`$ uses binary digits $`\{0,1\}`$. The binary bound follows since $`D_{n,1}(x)=S_n(x)-S_n(x)`$ and $`|S_n(x)-S_n(x)|\le|S_n(x)|^{\log_2 3}`$ for a sum of two-point sets in an abelian group. [Binary-to-ternary inequality (6)](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#how-many-signed-differences-a-binary-support-can-have)
