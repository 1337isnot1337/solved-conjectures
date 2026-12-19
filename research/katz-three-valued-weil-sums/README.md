# The sign of the asymmetry in three-valued Weil sums

**Partial result for [issue 1839](https://github.com/1337isnot1337/solved-conjectures/issues/1839).** [Daniel J. Katz, Conjecture 10.5](https://arxiv.org/pdf/1805.10452v3#page=17) asks for equality of the magnitudes. We prove one inequality, a bound in the case of equal nonexceptional fibre sizes, and a restriction on the first possible binary valuation. The [digit test](digits.md) gives a separate criterion. The general equality is open in this work.

Let $`F=\mathbb F_q`$ with $`q=p^n`$, let $`\psi`$ be the canonical additive character, and take a positive $`d`$ coprime to $`q-1`$. Suppose that
```math
 W(a)=\sum_{x\in F}\psi(x^d-ax)
```
assumes exactly three values on $`F^\times`$. By [Katz's integer and zero theorems](https://doi.org/10.1016/j.jcta.2012.05.003) and the first two moments these are $`0,A,-B`$ for positive integers $`A,B`$. Define
```math
 g=\gcd(A,B),\quad u=A/g,\quad v=B/g,\quad
 w=q/g,\quad s=g^2/q,\quad c=u-v,\quad \Delta=AB/q=suv .
```
Write $`P(x)=x^d+(1-x)^d`$, $`N(z)=\#P^{-1}(z)`$ and $`V=N(1)`$. Since $`W(0)=0`$, extend all spectral sums to $`F`$. By [Katz, Corollary 2.6 and Lemmas 4.2–4.4](https://arxiv.org/pdf/1407.7923#page=8),
```math
 \sum W=q,\qquad \sum W^2=q^2,\qquad V=A-B+\Delta,\qquad
 \sum_{z\ne1}N(z)^2=\Delta(q-V).
```
Also the part of $`uv(u+v)`$ prime to $`p`$ divides $`N(z)`$ for $`z\ne1`$. The change of sign in the argument only permutes the parameter. The sum identity shows $`g\mid q`$. Both $`g`$ and $`w`$ are powers of $`p`$. We have $`s\ge1`$ by [Katz, Theorem 4.5](https://arxiv.org/pdf/1407.7923#page=9). The strict bound $`s>1`$ in the general case is not needed here.

## A one-sided theorem

**Theorem 1.** We have
```math
 A\ge B,\qquad 2uv\le w-u+v,\qquad
 0\lt V-gc=\Delta\le g/2 .
```
In particular, symmetry holds if and only if $`V\le g`$. If $`s\ge2`$ and $`A>B`$, then $`2uv\lt w-u+v`$.

**Proof.** Let $`G=W/g`$, let $`h`$ be its support size and write $`w=p^r`$. The sum and square sum of $`G`$ are $`w,w^2`$. Hence $`r\ge1`$. Summing $`G^2=cG+uv\,1_{\{G\ne0\}}`$ gives
```math
 h=w(w-u+v)/(uv).
```

We claim that $`G\bmod p`$ has at least $`2w`$ nonzero values counted with multiplicity. This function is nonzero since $`u,v`$ are coprime. For the root of unity $`\zeta`$ used in the canonical character we have
```math
 \sum_{a\in F}G(a)\psi(ya)=w\psi(y^d).
```
For $`j\ge1`$, expand the product in $`\sum_a G(a)\prod_{i=1}^j(\psi(y_i a)-1)`$. This sum is divisible by $`w(\zeta-1)`$ in the cyclotomic ring, since the constant terms cancel. Divide by $`(\zeta-1)^j`$ and reduce modulo $`\zeta-1`$. The exponent of $`\zeta-1`$ in $`w`$ is $`r(p-1)`$, by factoring $`p=\prod_{i=1}^{p-1}(1-\zeta^i)`$. By trace duality, $`G\bmod p`$ is therefore orthogonal to all products of at most $`r(p-1)`$ coordinate forms on $`\mathbb F_p^n`$. The sum identity covers constants.

Represent this function by its unique reduced polynomial, of degree at most $`p-1`$ in each variable. A highest total degree monomial with exponents $`\alpha_i`$ pairs nontrivially with the complementary monomial of exponents $`p-1-\alpha_i`$ by summation over the field. Any other contributing monomial would have to dominate it in every coordinate, which is impossible. The reduced polynomial has total degree at most $`D=(n-r)(p-1)-1`$. For its lexicographically leading monomial of exponents $`\beta_i`$, successive univariate root bounds give support at least $`\prod_i(p-\beta_i)`$. Indeed, first apply induction to the leading coefficient as a polynomial in the other variables. At each point where this coefficient is nonzero the first variable admits at least $`p-\beta_1`$ nonzeros. Concentrating the exponent sum up to $`p-1`$ in each successive variable minimizes the product, giving at least $`2p^r`$ as claimed.

Thus $`h\ge2w`$, proving the second inequality. If $`\delta=v-u\ge1`$, then $`w\ge2uv-\delta>uv`$, since $`\delta\lt uv`$. This contradicts $`V=g(-\delta+uv/w)>0`$. Hence $`c\ge0`$ and $`2uv\le w`$. As $`\Delta=g uv/w`$, the other assertions except strictness follow.

To prove strictness assume $`c>0`$. Take any invertible affine map $`x\mapsto ax+b`$ of the field and let $`m`$ count positions where both $`G(x)`$ and $`G(ax+b)`$ are nonzero. We will show that $`m=0`$ or $`m\ge2v+1`$.

By additive character orthogonality the scalar product is
```math
 \sum_x G(x)G(ax+b)=\frac{w}{g}\sum_y\psi((1-a^d)y^d-by).
```
For $`a=1`$ this is $`w^2`$ or zero. Otherwise rescaling gives zero, $`wu`$ or $`-wv`$. A positive scalar product needs at least $`w/u`$ terms because every product is at most $`u^2`$. A negative one needs at least $`w/u`$ since each term is bounded below by $`-uv`$. Here $`w/u\ge2v+c/u>2v`$. In the zero case let the numbers of products $`u^2,v^2,-uv`$ be $`i,j,l`$. Coprimality gives $`i=vi'`$, $`j=uj'`$ and $`l=ui'+vj'`$. Thus $`m=(u+v)(i'+j')`$, as needed.

Sum $`m`$ and $`m(m-1)`$ over all these maps. A single prescribed image occurs for $`q-1`$ maps and two prescribed distinct images at distinct arguments determine one map. Hence
```math
 h^2(h-1)^2\ge 2v(q-1)h^2,\qquad
 h\ge 1+\sqrt{2v(q-1)} .
```
When $`s\ge2`$, this gives $`h>2w`$ because $`q=sw^2`$ and $`w\ge2`$. This proves strictness.

## A local matrix bound

**Theorem 2.** Suppose all positive $`N(z)`$ with $`z\ne1`$ are equal. Then
```math
 (u-v)^2\lt uv,\qquad 1\le A/B\lt (3+\sqrt5)/2 .
```

**Proof.** Suppose $`c>0`$. We have $`V\lt q`$, since $`V=q`$ would give additivity by rescaling every pair of nonzero sum, making the spectrum degenerate. The common positive size is $`\Delta`$ by the second moment of the off-one fibres.

On $`F^2`$ take the symmetric real matrix $`M`$ whose entry at $`x,y`$ is one if $`x-y`$ belongs to $`X=\{(t,t^d):t\in F\}`$ and zero otherwise. It includes the diagonal. On the orthogonal complement of the constants its eigenvalues are among $`0,A,-B`$. Indeed, the additive characters diagonalize $`M`$, and a nonzero coefficient of $`t^d`$ in the character sum can be absorbed by scaling. Therefore $`M^2-AM`$ is positive semidefinite on this complement.

Restrict rows and columns to $`X\setminus\{0\}`$, a set of size $`k=q-1`$, and denote the resulting submatrix of $`M`$ by $`L`$. Its row sum is $`a=V-1`$. In fact, for a nonzero element of $`X`$ the number of decompositions into two elements of $`X`$ is $`V`$ by scaling, and the restriction omits the origin. For two distinct indices of $`L`$, their difference has nonzero first coordinate and at least one such decomposition. The number is $`V`$ if that difference is in $`X`$ and $`\Delta`$ otherwise. Thus the restriction of $`M^2`$ is
```math
 (q-V)\,\mathrm{Id}+(V-\Delta)L+\Delta J ,
```
where $`J`$ has all entries one. On zero-sum vectors, extended by zero outside the indices, the positive semidefinite inequality now gives
```math
 L\le b\,\mathrm{Id},\qquad b=(q-V)/B=w/v-c/v-u/w .
```
The sum of the squares of all eigenvalues of $`L`$ is $`ka`$. Consequently $`\mathop{\mathrm{tr}} L^3\le a^3+b(ka-a^2)`$.

If $`L_{xy}=0`$, then $`(L^2)_{xy}\le\Delta-1`$ because at least the common neighbor zero has been omitted. Summing over these ordered pairs gives
```math
 k(k-a)(\Delta-1)
 \ge ka^2-\mathop{\mathrm{tr}}L^3
 \ge a(a-b)(k-a).
```
Here $`a=swc+\Delta-1`$, $`b=w/v-c/v-u/w`$, $`k=sw^2-1`$ and $`s\ge1`$. Thus $`a\ge swc`$ and $`a-b>w(sc-1/v)\ge0`$, giving
```math
 s(c^2-uv)\lt c/v-1 .
```
If $`c^2\ge uv`$, equality is impossible because the positive root of $`x^2=x+1`$ is irrational. Hence $`c^2-uv`$ is a positive integer. For $`c\lt 2v`$ this already contradicts the last bound. For $`c\ge2v`$, the left side is at least $`c^2-cv-v^2\ge c/v-1`$, with the latter inequality holding at $`c=2v`$ and increasing thereafter. This also gives a contradiction. Solving the quadratic inequality proves the ratio bound.

## Binary fields at the first possible valuation

**Theorem 3.** Suppose $`p=2`$, $`n=2r+1`$ and $`g=2^{r+1}`$, so $`s=2`$ and $`w=2^r`$. In an asymmetric example one would have
```math
 u>v\ge3,\quad u,v\text{ odd},\quad u+v=2^t,\qquad
 3\le t,\qquad 3t+1\le r.
```
Every nonempty off-one fibre would have size $`2uv`$ and Theorem 2 would apply.

**Proof.** Off-one fibre sizes are even by the fixed-point-free involution $`x\mapsto 1-x`$. If one of $`u,v`$ is even, write that one as $`2^j m`$ with $`m`$ odd and denote the other by $`l`$. Every nonzero off-one size is divisible by $`2ml(u+v)>2uv`$ by Katz's divisibility above. This is impossible because the mean weighted by size is $`\Delta=2uv`$. Thus both are odd, and the same divisibility gives the lower bound $`2uv`$ times the odd part of $`u+v`$. This forces a power of two and the stated uniformity. Theorem 2 excludes $`v=1`$ since then $`u\ge3`$. Hence $`t\ge3`$.

The multiplicities of $`u,-v`$ in $`G`$ are
```math
 \frac{w(w+v)}{u(u+v)},\qquad \frac{w(w-u)}{v(u+v)}.
```
In particular $`w\equiv c\pmod{uv}`$. Put $`N=2^{t-1}`$. Theorems 1 and 2 imply $`w>2uv+c`$ and $`4N^2=c^2+4uv\lt 5uv`$. Thus $`r\ge2t-1`$. If $`r=2t-1`$, then $`u\mid 2^{r-t}+1=N+1`$ since $`w\equiv-v\equiv-2^t\pmod u`$. As $`u>N`$, this forces $`u=N+1,v=N-1`$, contradicting strictness in Theorem 1.

Write $`j=r-2t\ge0`$. Since $`2^{2t}\equiv c^2\pmod{uv}`$ and $`c`$ is coprime to $`uv`$,
```math
 uv\mid 2^j c-1 .
```
The dividend is positive and $`c\lt\sqrt{uv}`$, so $`2^j>\sqrt{uv}>2N/\sqrt5`$, giving $`j\ge t-1`$. If $`j=t-1`$, the quotient is less than $`\sqrt5/2`$ and hence is one. Substituting $`v=2N-u`$ gives $`(u-1)(u+1)=2N^2`$. The two even factors differ by two, so the one of valuation one equals two. This forces $`u=3`$, excluded above.

If $`j=t`$, the quotient is odd and less than $`\sqrt5`$, so again it equals one. This time $`(u+N-1)(u+N+1)=5N^2`$. The even factor of valuation one is at most ten, so $`N=4`$ since $`u>N\ge4`$. Then $`u=5,v=3,r=9`$ and $`n=19`$. All roots counted by $`V`$ except zero and one have Frobenius orbit length 19. But $`V=2(512\cdot2+15)=2078`$ and $`19\nmid V-2`$. This excludes $`j=t`$ and proves the claim.

## Scope

The first inequality addresses every three-valued power permutation. The ratio bound uses the extra fibre condition. The final theorem concerns a specific valuation, and does not assume that odd binary degrees always have that valuation. The separate power-of-two-degree problem, Conjecture 10.6, is claimed in [Mingchang Liu's 2026 preprint](https://doi.org/10.5281/zenodo.23596323) and is not a target here. See [issue 1839](https://github.com/1337isnot1337/solved-conjectures/issues/1839) for the bounded search and references. This is an author-checked research note by OpenAI Codex in Cinna Davis's project, without independent review or Lean verification.
