# Growing Hankel orders and Stieltjes tails for overlap-one packings

**Partial results toward [Blitvić–Kammoun–Steingrímsson, Part II, Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44).** Write $M_n=N^1_\pi(n+1)$ for the original counts, starting with $M_0=1$. By value complementation assume $\pi_1\lt\pi_K$. Put

```math
 a=\pi_1-1,\quad b=K-\pi_K,\quad c=\pi_K-\pi_1,
 \quad p=a+b,\quad d=p+c=K-1 .
```

Here we treat $a,b\ge1$, $c\ge3$. The paper already handles the complementary cases. Constants may depend on the fixed pattern. The argument uses [Zixuan He, Theorem 2, equation (7)](https://doi.org/10.5281/zenodo.24799315) for a leading asymptotic, in addition to the [trunk integral](README.md). We obtain the following conclusions.

1. There exists $\epsilon>0$ such that for all sufficiently large $n$ the Hankel matrix $`(M_{n+i+j})_{i,j\ge0}`$ has **every minor of order at most $\epsilon n$ strictly positive**, with row and column indices in increasing order.
2. Define $\Lambda_m=-m\log\cos(\pi/m)$ for $m>2$. If

```math
 p>2,\qquad \Lambda_c>\Lambda_d+\Lambda_p, \tag{1}
```

then for some fixed $n_0$ the **whole sequence** $`(M_{n_0+j})_{j\ge0}`$ is Stieltjes. In particular this holds whenever $p\ge2c$. The representing measure has a positive density on the open positive axis.

For the last sufficient range, $m\Lambda_m$ is decreasing in $m>2$ because $-\log\cos u$ divided by $u^2$ increases on $`(0,\pi/2)`$. Indeed $\tan u/u$ increases there and we may integrate $\tan u$ from zero. Thus $\Lambda_p+\Lambda_d\le(1/2+1/3)\Lambda_c$ in that range.

Neither statement gives the conjectured Stieltjes property **from $n=0$**. A tail may fail to extend backwards. Separately, [the positive recursion](ROWS.md) bounds all order-two minors from the start and yields a quantitative ratio inequality.

## 1. An approximation with exponential accuracy

Write

```math
 w(t)=\frac{t^a(1-t)^b}{a!b!},\qquad
 L=\int_0^1 w(t)^{1/c}\,dt,\qquad
 D=d^d(L/c)^c,\qquad A_n=M_n/D^n.
```

The key estimate is proved in [the contour argument](CONTOUR.md). There exists a positive continuous function $h$ on $`(0,\infty)`$ equal to $x$ for all sufficiently small $x$ and satisfying

```math
 h(x)\sim C x^\nu e^{-px}\quad(x\to\infty)
```

for $C>0$ and some real $\nu$. With $\alpha=\Lambda_c-\Lambda_d>0$, it gives

```math
 e_n=A_n-\int_0^\infty x^{pn}h(x)\frac{dx}{x},
 \qquad |e_n|\le n^{O(1)} n^{pn} e^{-pn-\alpha n} \tag{2}
```

for sufficiently large $n$. Here $\Lambda_c>\Lambda_d$ follows by the same monotonicity as above. The exponential accuracy matters. A ratio-one asymptotic alone does not control cancellations in large determinants.

## 2. Positivity through a linear range of orders

Fix $n$ large. Given real $v_0,\ldots,v_r$ let $P(t)=\sum_{j=0}^r v_j t^j$. The quadratic form with matrix entries $n^{-p(i+j)}A_{n+i+j}$ for $0\le i,j\le r$ is

```math
 \int_0^\infty x^{pn}P((x/n)^p)^2 h(x)\frac{dx}{x}
 +\sum_{i,j=0}^r v_i v_j n^{-p(i+j)} e_{n+i+j}. \tag{3}
```

For $r\le n$ the absolute value of the second term is bounded by

```math
 n^{O(1)} n^{pn}e^{-pn-\alpha n} C_1^{r}\sum_{i=0}^r v_i^2.
```

Indeed for $k=i+j$ the extra logarithm from $(n+k)^{p(n+k)}e^{-p(n+k)}$ after scaling and removal of the main factor is $`p\int_0^k\log(1+u/n)\,du\le pk\log3`$.

For fixed $\eta>0$ small enough, use $x/n\in[1,1+\eta]$ in the first term. On this interval $p(\log(x/n)-x/n+1)\ge-\alpha/3$. With $t=(x/n)^p$, the term is at least

```math
 n^{-O(1)} n^{pn} e^{-pn-\alpha n/3}
 \int_1^{(1+\eta)^p}P(t)^2\,dt .
```

On this fixed nondegenerate interval the integral is at least $C_2^{-r-1}\sum v_i^2$ for a constant $C_2>1$. For example, expand $P$ in the orthonormal Legendre polynomials shifted to this interval. Their coefficient norms are at most exponential in the degree plus one, by the recurrence $`(j+1)L_{j+1}=(2j+1)tL_j-jL_{j-1}`$ before the affine change and the normalization by a constant times $\sqrt{2j+1}$. Cauchy–Schwarz gives the asserted estimate.

Taking $r\le\epsilon n$ with $\epsilon>0$ sufficiently small, the integral strictly dominates the error for every nonzero vector. This proves positive definiteness in (3). Positive scaling of rows and columns preserves the signs. Every contiguous minor of the required order in the infinite Hankel matrix is the determinant of such a leading block with $n$ replaced by a possibly larger integer. Apply the Fekete–Schoenberg criterion on each finite square section to obtain assertion 1. See [Khare, lecture notes, Lemma 4.9](https://math.iisc.ac.in/~khare/teaching/Math341-notes.pdf) for the finite-order version.

## 3. Exact moment correction for the tail

Assume (1), so $\alpha>\Lambda_p$. Choose a real $B$ such that

```math
 p\sec(\pi/p)\lt B\lt p\exp(\alpha/p).
```

For integers $j\ge0$ define the real functions

```math
 g_j(x)=\frac1{2\pi}\int_{-\pi}^{\pi}
 e^{-ij\theta}\, Bx e^{-i\theta/p}
 \exp(-Bx e^{-i\theta/p})\,d\theta .
```

Reality follows from conjugate symmetry, and $|g_j(x)|\le Bx\exp(-Bx\cos(\pi/p))\ll h(x)$ uniformly in $j$. For integers $k\ge0$ the ordinary gamma integral in the right half-plane, followed by Fourier orthogonality, gives

```math
 \int_0^\infty x^{pk}g_j(x)\frac{dx}{x}
 =\mathbf{1}_{k=j}\frac{\Gamma(pk+1)}{B^{pk}} .
```

All these integrals are absolutely convergent by the preceding bound. From (2) and Stirling's formula,

```math
 \left|\frac{e_j B^{pj}}{\Gamma(pj+1)}\right|
 \le j^{O(1)}\exp\big((p\log(B/p)-\alpha)j\big)
```

for large $j$. The exponent coefficient is negative. Hence for $n_0$ large enough

```math
 \widetilde h(x)=h(x)+
 \sum_{j\ge n_0}\frac{e_j B^{pj}}{\Gamma(pj+1)}g_j(x)
```

is between $h(x)/2$ and $3h(x)/2$. Integration term by term is justified for every nonnegative moment. For every $k\ge n_0$ it gives $`\int_0^\infty x^{pk}\widetilde h(x)\,dx/x=A_k`$. Push forward the positive finite measure $`(D x^p)^{n_0}\widetilde h(x)\,dx/x`$ by $x\mapsto D x^p$ to prove assertion 2.

The correction can start late because its coefficients decay exponentially. This argument provides no positivity guarantee if the missing early coefficients are also inserted. The [audit and test notes](TAIL-AUDIT.md) record the scope and dependencies.
