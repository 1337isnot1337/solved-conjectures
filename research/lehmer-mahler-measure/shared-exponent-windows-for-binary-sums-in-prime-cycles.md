# Shared exponent windows for binary sums in prime cycles

Fix $`0<a<1`$ and $`C,\delta>0`$. On a dyad $`X<p\le2X`$, consider every mark $`x\in\mathbb F_p^\times`$ and every integer width $`n\le C\ln p`$ satisfying

```math
                 q=\mathop{\mathrm{ord}}_p(x)\ge p^a,\qquad
                 Y=|S_n(x)|\ge p^\delta .
```

Here $`S_n(x)`$ is the binary subset-sum set of $`1,x,\ldots,x^{n-1}`$. There exists $`b=b(a)>0`$ such that, with $`\mu=\min(\delta,b)`$, any fixed $`k`$ satisfying $`(k-1)\mu>2`$ gives the following conclusions.

* The same $`k`$ integer offsets $`D_j`$, including zero, give a positive spectral gap at every qualifying $`(p,x,n)`$ in the dyad. The additive walk chooses one of the signed jumps $`\pm x^{D_j+i}`$ uniformly, with $`0\le i<n`$. Its gap is bounded below in terms of $`a,C,\delta,k`$.
* At widths $`n\ge\lceil\log_2 p\rceil`$, the binary sums over these $`k`$ windows occupy at least $`(1-p^{-c})p`$ residues for a fixed $`c>0`$. A translated copy of the $`k`$ windows then gives exact binary coverage in $`2k`$ disjoint windows. At every qualifying width, including shorter ones, $`2k`$ disjoint windows suffice for exact coverage using a second independent choice of offsets.
* Along $`X=2^l`$ one may fix the real relative positions of the offsets once and round them at each scale. Almost every such pattern works on all sufficiently large dyads. The windows lie within the first $`q`$ exponent sites.

The growth hypothesis concerns the initial $`n`$ sites. The coverage conclusions use separated intervals of powers. Conversely, full coverage by $`2k`$ windows implies $`Y^{2k}\ge p`$. A fixed positive spectral gap on $`k`$ windows also forces $`Y\ge p^\epsilon`$ for fixed $`\epsilon>0`$ by the finite sine-digit test. [The converse from wider digits](how-many-dilations-make-the-power-cayley-graph-expand.md#a-finite-converse-using-wider-digits)

## Sampling the spectrum with integer offsets

Set $`T=\lfloor X^a/3\rfloor`$. For large $`X`$, the first $`T`$ powers form a proper multiplicative progression of length at least $`p^{a/2}`$ since $`T\le q`$. Its additive Fourier bias is at most $`p^{-b}`$, decreasing $`b=b(a)>0`$ to absorb the implied constant. Thus for $`D`$ uniform on $`\{0,\ldots,T-1\}`$ and every $`z\ne0`$,

```math
                 |\mathbb E_D e_p(zx^D)|\le p^{-b},\qquad
                 e_p(v)=\exp(2\pi i v/p).                             \tag{1}
```

The same sampling interval works at all primes and marks. [Additive Fourier bias on a multiplicative window](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

Write $`\lambda_x(h)=n^{-1}\sum_{i<n}(1-\cos(2\pi h x^i/p))`$. On the $`Y`$ endpoints with uniform probability take the unit vectors $`f_h(s)=e_p(hs)`$. For $`h\ne0`$, the matrix of the averaged projection onto $`f_{hx^D}`$ in orthonormal site coordinates has entries $`Y^{-1}\mathbb E_D e_p(hx^D(s-s'))`$. Its diagonal equals $`1/Y`$. By (1) the absolute row sums bound its operator norm by $`1/Y+p^{-b}`$.

Choose a binary representative of each endpoint. If $`\lambda_x(h')\le\eta`$, the sum of squared centered phases $`[h'x^i]_p^2/p^2`$ is at most $`\eta n/8`$. Centering each binary digit about $`1/2`$ bounds the resulting phase of $`f_{h'}`$, up to a common rotation, by $`\pi n\sqrt{\eta/8}`$. Taylor expansion approximates the vector to pointwise error at most $`1/2`$ in the span of squarefree digit monomials of degree at most $`r=\min(n,\lceil 2\pi e n\sqrt\eta\rceil)`$. If $`r=n`$ the span contains the vector exactly. Its squared projection is at least $`3/4`$. Taking a trace on this span gives

```math
 \Pr_D\{\lambda_x(hx^D)\le\eta\}
   \le \tfrac43 (Y^{-1}+p^{-b})\sum_{j=0}^r\binom nj
   \le p^{-\mu+\varepsilon}                                           \tag{2}
```

for any fixed $`\varepsilon>0`$, after choosing $`\eta=\eta(C,\varepsilon)>0`$ sufficiently small and $`p`$ large. The last step uses the binomial entropy bound. [The endpoint Taylor approximation](how-many-dilations-make-the-power-cayley-graph-expand.md#counting-characters-with-small-angles-from-the-actual-support)

## The first window reduces the number of tests

At one prime, at most $`p^{1+\varepsilon}`$ pairs $`(x,h)`$ satisfy $`\lambda_x(h)\le\eta`$ if $`\delta\log_2 p\le n\le C\ln p`$ and $`\eta=\eta(C,\delta,\varepsilon)`$ is sufficiently small. For the proof, take independent differences $`Z_i`$ of two independent Poisson variables of mean $`t/2`$. Their characteristic function is $`e^{-t(1-\cos v)}`$. Put $`a_{p,t}=\Pr(Z_i=0\bmod p)`$. Orthogonality in $`h`$, followed by counting roots of $`\sum_{i<n} Z_i U^i`$, gives

```math
  \sum_{x\ne0}\sum_h e^{-tn\lambda_x(h)}
       \le p^2 a_{p,t}^{\,n}+pn .                                    \tag{3}
```

The zero polynomial requires all $`n`$ coefficients to vanish modulo $`p`$. Every other polynomial has at most $`n-1`$ roots. At fixed $`t`$, $`a_{p,t}`$ tends to $`\Pr(Z_i=0)=\int_0^1 e^{-t(1-\cos 2\pi u)}\,du\ll t^{-1/2}`$. Choose $`t`$ large enough in terms of $`\delta`$ that $`a_{p,t}^n\le 1/p`$ for large $`p`$ in the stated width range. The factor $`e^{tn\eta}`$ for counting low modes costs at most $`p^{\varepsilon/2}`$ for sufficiently small $`\eta`$. This proves the pair bound.

Set $`D_1=0`$ and choose $`D_2,\ldots,D_k`$ independently as in (1). A common nonzero mode with average defect at most $`\eta/k`$ already has defect at most $`\eta`$ at the first window. By (2) its other $`k-1`$ defects are all at most $`\eta`$ with probability at most $`p^{-(k-1)(\mu-\varepsilon)}`$. Equation (3) bounds the number of initial candidates because $`2^n\ge Y\ge p^\delta`$. There are $`O(\ln X)`$ widths and at most $`2X`$ primes. Since $`(k-1)\mu>2`$, a sufficiently small $`\varepsilon`$ makes the probability of any failure in the dyad $`O(X^{-c_1})`$ for some $`c_1>0`$.

## Near-full support and exact coverage

Let $`\nu_x`$ be the uniform law on $`S_n(x)`$, with $`\widehat\nu_x(h)=\mathbb E_{s\sim\nu_x}e_p(hs)`$. For $`h\ne0`$, (1) applied to differences of independent endpoints gives

```math
         \mathbb E_D|\widehat\nu_x(hx^D)|^2\le Y^{-1}+p^{-b}.         \tag{4}
```

For $`n\ge\lceil\log_2 p\rceil`$ use the fair binary word law $`\rho_x`$ on the first window and independent copies of $`\nu_x`$ on the others. Denote their dilated convolution by $`\pi_x`$. As in (3), now using the difference of two fair binary words with diagonal probability $`2^{-n}`$,

```math
               \sum_{x\ne0}\sum_h|\widehat\rho_x(h)|^2
                        \le p^2 2^{-n}+pn\le p(n+1).                 \tag{5}
```

Let $`E_x=\sum_{h\ne0}|\widehat\pi_x(h)|^2`$. Combining (4) and (5), the expected sum of $`E_x`$ over qualifying marks, primes and these widths in the dyad is at most $`X^{2-(k-1)\mu+o(1)}`$. Outside an event of probability $`O(X^{-c_2})`$, every individual $`E_x`$ is $`O(X^{-c_2})`$ for some $`c_2>0`$. By Parseval, the missing fraction of the field is at most $`E_x`$. Thus the support $`B`$ has more than $`p/2`$ points, and $`B+x^R B=\mathbb F_p`$ at every mark for any common integer shift $`R`$.

For general qualifying widths use $`\nu_x`$ on every window. Write $`E'_x`$ for the nonprincipal squared Fourier mass of their dilated convolution. Parseval at the first window and (4) at the others give

```math
       \mathbb E E'_x \le \frac pY(Y^{-1}+p^{-b})^{k-1}
                         \le p^{1-\delta-(k-1)\mu+o(1)} .
```

Take an independent second $`k`$-window family with squared Fourier mass $`E''_x`$ defined the same way. The expected sum of $`E'_xE''_x`$ over the dyad is at most $`X^{4-2\delta-2(k-1)\mu+o(1)}`$, which tends to zero by a power. Outside a polynomially small failure event every product is less than one. The sum of the absolute nonprincipal Fourier coefficients of the convolution of the two families is at most $`\sqrt{E'_xE''_x}<1`$ by Cauchy–Schwarz. Fourier inversion gives positive mass at every residue.

Shift the second family by $`R=T+\lceil C\ln(2X)\rceil`$ to separate the two families. This permutes its Fourier frequencies and preserves its squared mass. For $`X=2^l`$ fix $`\theta_1=0`$ and choose the real numbers $`\theta_2,\ldots,\theta_k`$ independently and uniformly on $`[0,1)`$. Use $`D_j=\lfloor T\theta_j\rfloor`$ at each scale. Choose a second independent pattern for the general-width assertion. Each dyad has exactly the uniform marginals used in the proof. The failure probabilities are summable over $`l`$, so Borel–Cantelli gives eventual simultaneous success for almost every choice. Almost surely the positions within each family are distinct. After rounding, their gaps exceed $`C\ln(2X)`$ at all sufficiently large scales. Both families fit in $`[0,2T+2\lceil C\ln(2X)\rceil)`$, of length less than $`q`$. On the original binary width the second family can simply be the shifted copy of the first.

## One ratio gives full coverage with ordinary binary digits

At an arbitrary prime let $`A=S_n(x)`$ have $`Y\ge2`$ elements and put $`m=\lceil\ln p/\ln Y\rceil`$. For uniform $`z\in\mathbb F_p^\times`$ set $`B_z=A+zA+\cdots+z^{m-1}A`$. Sample two independent tuples of $`m`$ uniform elements of $`A`$. Unless they are identical, equality of their evaluations gives a nonzero polynomial of degree at most $`m-1`$ vanishing at $`z`$. Thus the mean collision probability of the evaluated law is at most

```math
            Y^{-m}+\frac{m-1}{p-1}\le \frac m{p-1}.
```

For at least half the ratios this collision probability is at most $`2m/(p-1)`$, giving $`|B_z|\ge(p-1)/(2m)\ge p/(3m)`$ when $`p\ge3`$. If $`p\ge9m^2`$, Cauchy–Davenport gives size at least $`\min(p,(3m+1)(|B_z|-1)+1)=p`$ for the sum of $`3m+1`$ copies of $`B_z`$ dilated by $`1,z^m,\ldots,z^{3m^2}`$. These are exactly $`m(3m+1)`$ consecutive dilations $`z^i A`$, each using ordinary binary digits. Since $`m\le\lceil\log_2p\rceil`$, the condition on $`p`$ holds for every sufficiently large prime. This construction permits any nonzero ratio and treats the dilated windows as separate labeled copies.
