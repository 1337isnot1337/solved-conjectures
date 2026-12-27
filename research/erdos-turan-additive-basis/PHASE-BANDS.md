# A four-scale construction for Hesse’s fourth-moment infimum

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`\mathcal H`$ be the space of holomorphic functions on $`\{\Re w>0\}`$, with the topology of locally uniform convergence. Call a random element $`G`$ of $`\mathcal H`$ admissible if
```math
 \mathbb E|G(1)|^2=1,\qquad
 G \ \stackrel{\mathrm{law}}{=}\ [w\mapsto c^{1/4}G(cw+iy)]
 \quad(c>0,\ y\in\mathbb R).
```
The equality concerns the law of the whole function. Write
$`\kappa_{\mathrm{opt}}=\inf_G \mathbb E|G(1)|^4`$ over admissible laws.

**Theorem.** There is an admissible law with
```math
 \mathbb E|G(1)|^4 < \frac{143}{125}=1.144.
```

Jana Hesse defined this extremum in [1, §6, pp. 10–13], proved attainment and obtained
$`1367141/1250000<\kappa_{\mathrm{opt}}<1.25015`$.
Her upper bound uses a random logarithmic offset and six frequencies per scale. Each scale has its own independent pair of phases. We keep the offset and let each scale use phases from four successive scales. This permits cancellation in the square of the function between terms with different scale separations.

The theorem improves the upper bound in [1, (6.1)]. Hesse’s arithmetic argument for additive bases needs a **lower** bound on a fourth moment. The law below yields no improvement to the lower bound of eight for the limsup of the ordered representation count under eventual coverage in [1] and no resolution of the Erdős–Turán conjecture [2].

## 1. The law

Set $`r=25/8`$, $`Q=r^4`$, $`b=Q^{-1}=4096/390625`$ and $`\ell=\log Q`$. In each row the first four entries are $`z=(z_0,z_1,z_2,z_3)`$ and the last entry is $`1000c_z`$.

```text
 1  0  0  0    1000
 2 -1  0  0    -405
 3 -2  0  0     110
 4 -3  0  0     -20
 2 -2  1  0     110
 2  0 -1  0     -95
 1 -1  1  0      30
 3 -1 -1  0      65
 3 -3  1  0     -71
 4 -2 -1  0     -27
 4 -4  1  0      28
 2 -3  2  0     -27
 2  0  0 -1     -25
 2  0 -2  1      29
 2 -2  2 -1     -27
 1 -1  0  1      21
 2 -2  0  1      26
 3 -1  0 -1      19
 3 -3  0  1     -17
```

Let $`U`$ be uniform on $`[0,\ell)`$ and let $`(\theta_n)_{n\in\mathbb Z}`$ be independent uniform angles modulo $`2\pi`$, independent of $`U`$. Put
```math
 \lambda_n=e^U Q^n,\qquad \xi_z=\sum_{j=0}^3 z_j b^j,\qquad
 H(w)=\sum_{n\in\mathbb Z}\lambda_n^{1/4}
 \sum_z c_z\exp\left(i\sum_{j=0}^3 z_j\theta_{n-j}-\lambda_n\xi_z w\right).
 \tag{1}
```
Each $`z_0`$ is positive and $`|z_j|\le4`$, so $`\xi_z\ge1-4b/(1-b)>0`$. On any compact subset of the half-plane the absolute sum is bounded uniformly in all the random parameters. The negative end of the series is bounded by a geometric series and the positive end has exponential damping in $`\lambda_n`$. In particular, the sample functions are holomorphic and we may expand the moments below.

A translation $`w\mapsto w+iy`$ changes $`\theta_m`$ to $`\theta_m-\lambda_m y`$. Indeed $`\sum_j z_j\lambda_{n-j}=\lambda_n\xi_z`$. Conditional on $`U`$ the translated angles still have product uniform law. For $`c^{1/4}H(cw)`$, write $`U+\log c=U'+h\ell`$ with $`0\le U'<\ell`$ and $`h`$ integral. Then $`c\lambda_n=e^{U'}Q^{n+h}`$. Reindexing all the angles by the same integer preserves their product law even conditional on $`U`$, and $`U'`$ is uniform. This proves both invariances.

## 2. Which products add before squaring?

For a nonnegative function $`g`$, partitioning the real line into intervals of length $`\ell`$ gives
```math
 \mathbb E_U\sum_n g(\lambda_n)=\frac1\ell\int_0^\infty g(t)\frac{dt}{t}.
 \tag{2}
```
The characters of the independent angles in (1) are distinct. Their highest nonzero index gives $`n`$ and then their entries give $`z`$. Orthogonality and (2), with the integral of $`t^{-1/2}e^{-2\xi_z t}`$, yield
```math
 m=\mathbb E|H(1)|^2=\frac{\sqrt{\pi/2}}{\ell}M,\qquad
 M=\sum_z\frac{c_z^2}{\sqrt{\xi_z}}.
 \tag{3}
```

For a term of $`H(1)^2`$, write the larger scale index as $`n`$ and the smaller as $`n-d`$, $`d\ge0`$. The coefficient of $`\theta_n`$ is positive even for $`d=0`$, so the character still determines $`n`$. Extend rows by zeros and write the entries of the character in descending order from $`n`$ as
```math
 v=z+S^d y,\qquad (S^d y)_j=y_{j-d},\qquad
 x_v=\sum_{j\ge0}v_j b^j=\xi_z+b^d\xi_y.
```
Here $`y`$ denotes a second row. Use all ordered pairs of rows and set $`a_0=1`$, $`a_d=2`$ for $`d>0`$. For $`d=0`$ the ordered row pairs already give the full square. For $`d>0`$ the assignment of rows to the higher and lower scales is fixed, but the two factors can occur in either order.

For example, the first row used twice at $`n`$ gives $`v=(2,0,\ldots)`$. The second row at $`n`$ paired with the first row at $`n-1`$ gives the same $`v`$. After removing the common factor $`\sqrt{\lambda_n}e^{-\lambda_n x_v}`$, their contributions are $`1`$ and $`-2(405/1000)r^{-1}`$. They add before the squared modulus is taken.

**Separation of the tail.** If $`d\ge7`$, then $`v_d=y_0>0`$. Any other representation $`v=z'+S^e y'`$ must have $`e\ge d-3\ge4`$. The first four entries now give $`z'=z`$. In $`v-z`$ the first nonzero position gives $`e=d`$ and the remaining entries recover $`y`$. Thus no tail triple collides with another triple, including those with $`d\le6`$.

For the remaining characters define
```math
 T_v=\sum_{\substack{0\le d\le6,\ z,y\\ z+S^d y=v}}
        a_d c_z c_y r^{-d},\qquad
 W=\sum_v\frac{T_v^2}{2x_v}.
```
The coefficient at $`(n,v)`$ in this finite range of separations is
$`\sqrt{\lambda_n}e^{-\lambda_n x_v}T_v`$, since $`Q^{-d/4}=r^{-d}`$.
Orthogonality followed by (2) integrates its squared modulus with the factor
$`\int_0^\infty e^{-2t x_v}\,dt=1/(2x_v)`$. The isolated tail terms give
```math
 \ell\,\mathbb E|H(1)|^4=W+
 \sum_{d\ge7}\sum_{z,y}\frac{2c_z^2c_y^2 r^{-2d}}{\xi_z+b^d\xi_y}
 \le W+E,\qquad
 E=\frac{2r^{-12}}{r^2-1}
    \left(\sum_z c_z^2/\xi_z\right)\left(\sum_y c_y^2\right).
 \tag{4}
```
For the inequality drop the positive $`b^d\xi_y`$ in the denominator and sum the geometric series.

## 3. Finite certificate

The following bounds use terminating decimals as exact rationals.
```math
 M>1.14889,\qquad W<0.520373,\qquad E<0.0000004,\qquad
 \log r<1.139435,\qquad \pi>3.14159.
 \tag{5}
```
Here are full reproduction instructions for (5).

1. For each row form the rational $`\xi_z`$ from (1). In (3) replace each $`\sqrt{\xi_z}`$ by
   $`10^{-12}(1+\lfloor\sqrt{\lfloor10^{24}\xi_z\rfloor}\rfloor)`$. This increases the denominator and gives a rational lower bound for $`M`$. Evaluate $`E`$ directly from (4).
2. Start a map of ten-integer keys with value zero. For each $`d=0,\ldots,6`$ and each of the $`19^2`$ ordered pairs, start a fresh zero key. For $`j=0,\ldots,3`$ add $`z_j`$ at position $`j`$ and $`y_j`$ at position $`d+j`$, with positions numbered from zero. Add $`a_dc_zc_y/r^d`$ to the map at this key. After all additions, sum the square of each map value divided by $`2\sum_{j=0}^9 v_j b^j`$ for its key $`v`$. This gives $`W`$ using only rational operations.
3. With $`u=(r-1)/(r+1)`$ use the upper bound
   $`2\sum_{j=0}^{23}u^{2j+1}/(2j+1)+2u^{49}/(49(1-u^2))`$ for $`\log r`$, by the geometric tail estimate. Write $`A_N(t)=\sum_{j=0}^{N-1}(-1)^j t^{2j+1}/(2j+1)`$. Machin’s identity and the alternating series bound give $`\pi>16A_{12}(1/5)-4A_5(1/239)`$.

A second way to reproduce step 2 is to take the $`7\cdot19`$ frequencies $`b^i\xi_z`$, $`0\le i\le6`$, with coefficients $`r^{-i}c_z`$. Form their full ordered convolution by ordinary frequency addition. Keep those output frequencies with a summand from $`i=0`$. Equality of two pair frequencies is equivalent to equality of the corresponding vectors. Indeed their difference is an integer polynomial in $`b`$ with coefficients of magnitude at most $`16`$. If nonzero, its leading coefficient would be divisible by $`390625`$ by the rational root theorem. The retained classes therefore contain exactly $`19^2(1+2\cdot6)=4693`$ ordered pairs and no pairs using only lower scales. Squaring each retained coefficient and dividing by twice its frequency gives the same summands of $`W`$.

Finally $`G=H/\sqrt m`$ is admissible by (3) and the invariances. Equations (3)–(5) give
```math
 \mathbb E|G(1)|^4
 \le\frac{8\log r}{\pi}\frac{W+E}{M^2}
 <\frac{8(1.139435)(0.520373+0.0000004)}{3.14159(1.14889)^2}
 <\frac{143}{125}.
```

## References

[1] Jana Hesse, *On Representation Counts of Asymptotic Additive Bases of Order Two*, v0.1.0. See §6, especially (6.1)–(6.3), and §7.1, (7.2), for the arithmetic comparison. https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=10

[2] Erdős Problems, *Problem 28*. https://www.erdosproblems.com/28
