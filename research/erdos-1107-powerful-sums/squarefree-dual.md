# Squarefree moduli and the exceptional integer frequencies

Put $a=r+1$, $b=r$, $s=r+1$, $m=2s$, $D=a+b$, $d=D-1=2r$, with $r\ge3$. Write $F=\sum u_i^a v_i^b$ and let $K_q(n;\xi)$ be the unnormalized Fourier transform of the all-unit fibre $F=n\pmod q$. Assume all coordinates $H_i,L_i$ of $\xi$ are units modulo $q$. Put $W_i=H_i^aL_i^b$.

There is a nonzero integer polynomial $\Delta(W_1,\ldots,W_s)$, depending only on $r$, with the following properties.

* For squarefree $q$ coprime to $2ab$, uniformly in every integer target $n$,

```math
|K_q(n;\xi)|\ll_{r,\epsilon} q^{(m-1)/2+\epsilon}
             \gcd(q,\Delta(\mathbf W))^{1/2}.
```

* In the integer box $1\le |H_i|,|L_i|\le Z$, the number with $\Delta=0$ has order $Z^{m-2}$, with the explicit main term below. After excluding all repetitions $W_i=W_j$, the count is between $c_rZ^{m-4}$ and $O_{r,\epsilon}(Z^{m-4+\epsilon})$.
* For each remaining vector with $\Delta\ne0$, summing $|K_q(n;\xi)|$ over the permitted squarefree moduli $q\le Q$ gives $O_{r,\epsilon}(Q^{(m+1)/2+\epsilon}Z^\epsilon)$, uniformly in $n$.

These estimates treat the prime conductors omitted by the [prime-power zero-fibre identity](zero-fibre.md). The last bound averages over moduli at a fixed frequency. The frequency box needed for an exact integer changes with the modulus.

### The polynomial and the toric exponential sum

For every subset $J$ of size at least two, form
$P_J=\prod (\sum_{i\in J}\alpha_i)$ over all independent choices $\alpha_i^d=W_i$. This is an integer polynomial in the $W_i$: symmetry in the roots of each monic polynomial $T^d-W_i$ expresses its coefficients through the elementary symmetric functions. As a polynomial in any one $W_i$ its leading coefficient is a sign, seen by selecting the corresponding root from every factor. Let $\Delta$ be the product of the $P_J$. Reduction at every $p\nmid d$ retains exactly the test for a vanishing subsum over the algebraic closure. In particular, for a fixed good prime, the number of unit frequency vectors with $\Delta=0\pmod p$ is $O_r(p^{m-1})$, by the polynomial root bound and the uniform unit fibres of $(H,L)\mapsto H^a L^b$.

Work first at $p\nmid 2ab$. Additive orthogonality gives $pK_p$ as the complete sum of the phase

```math
f(t,\mathbf x)=tF(\mathbf x)+\xi\cdot\mathbf x-nt.
```

At $t=0$ the term is one since $m$ is even and all dual coordinates are nonzero. The other terms constitute a toric sum in $m+1$ variables. The convex hull of the exponent vectors and the origin has full dimension, by the $m$ linear coordinates and any mixed monomial. Consider a face excluding the origin. A supporting linear functional attains a strictly positive maximum there. For its face polynomial to have a torus critical point, every active pair must contain its mixed monomial and both linear terms. Otherwise one coordinate derivative consists of a single nonzero monomial, since $p\nmid ab$. If $-nt$ is present on the face along with an active triple, the weights of $t,u_i,v_i$ are all the same strictly positive maximum; the mixed monomial would have strictly larger weight. A face with $-nt$ alone has no critical point either.

Thus at a critical point the indices form a nonempty subset $J$ of active triples and the $t$ derivative gives $\sum_{i\in J} w_i=0$, where $w_i=u_i^a v_i^b$. The other derivatives give $u_i=-ta w_i/H_i$ and $v_i=-tb w_i/L_i$. Hence $w_i^d$ is a common nonzero scalar times $W_i$ on $J$. The subsum would force $P_J=0$, and a one-term subsum is impossible. This checks every face, including faces confined to some of the pairs. When $p\nmid\Delta$, Denef and Loeser's torus bound now gives $O_r(p^{(m+1)/2})$ for the sum over $t\ne0$. It uses the full-dimensional Newton polytope, concentration of compactly supported cohomology in its middle degree, and the weight upper bound there. Its normalized volume is bounded in terms of $r$. [Denef–Loeser, Theorem 1.3 and §1.4](https://webusers.imj-prg.fr/~francois.loeser/inv91.pdf)

For arbitrary $\mathbf W$ and fixed $t\ne0$, the sum over $\mathbf x$ factors. Each two-variable phase $t u^a v^b+H u+L v$ gives $O_r(p)$ by the same theorem: a critical face would have to contain both linear terms and the mixed term, and their three weights cannot have the same strictly positive maximum. Its polytope is full dimensional. Summing over $t$ and dividing by $p$ gives the bound $O_r(p^{m/2})$ at the exceptional primes. The Chinese remainder theorem multiplies the prime transforms, with each frequency scaled by a unit depending on the prime. This multiplies all $W_i$ at that prime by the same unit power and preserves the vanishing test. The product of the fixed constants is $O_{r,\epsilon}(q^\epsilon)$. For $\Delta\ne0$, use $\sum_{q\le Q}\gcd(q,\Delta)^{1/2}\le Q\sum_{e\mid |\Delta|}e^{-1/2}$ and $|\Delta|\ll_r (2Z)^{O_r(1)}$ to obtain the modulus average.

### Counting the integral degeneracies

Take $K=\mathbb Q(\mu_d)$ and adjoin all the chosen radicals. The extension is Galois over $K$, and each radical is an eigenvector for the Galois group since the group fixes $\mu_d$. Two eigencharacters agree exactly when the ratio of their radicals lies in $K$. In a minimal vanishing subsum all eigencharacters must agree: the character projections split different characters and would produce a shorter vanishing subsum. Consequently, for any two positions in such a subsum, $W_i/W_j$ is a $`d`$th power in $K$. Every rational prime $\ell\nmid d$ is unramified in $K$, so its valuation on $W_i/W_j$ is divisible by $d$.

Here is the count of ordered index pairs satisfying that necessary valuation test. Write $S$ for the primes dividing $d$. Since $a=r+1$ and $b=r$, the valuations of $|H_i|,|H_j|$ agree modulo $r$ away from $S$. For each $H$ write $|H|=c h x^r$, with $c$ supported on $S$ with exponents less than $r$, and $h$ positive, $r$-free and prime to $S$. There are boundedly many $c$, and the two $h$ must agree. Summing $(Z/h)^{2/r}$ up to $Z$ gives $O_r(Z)$ choices for the two $H$ coordinates, including signs.

Given those coordinates, the condition on $|L_i|,|L_j|$ prescribes their relative square class away from $S$. Indeed outside $S$ the valuations of $H_i/H_j$ equal those of $(x_i/x_j)^r$, so those of $(x_i/x_j)^a L_i/L_j$ must be even. If $g(e)$ counts $1\le L\le Z$ in an outside-$`S`$ square class $e$, the number with any prescribed relative class is at most $\sum_e g(e)^2$ by Cauchy–Schwarz in the square-class group. The same decomposition with exponent two gives $\sum_e g(e)^2\ll_r Z\log(2Z)$. Thus a specified pair has only $O_r(Z^2\log(2Z))$ choices in its four coordinates. We use this necessary condition on two positions of a minimal subsum.

For the sharper bound, take a minimal vanishing subsum when the $W_i$ are distinct. It has at least three terms, since $d$ is even and opposite radicals have equal $`d`$th powers. Pick two positions in the subsum and reserve a third for last. Apply the pair bound to the first two. Once the other coordinates are fixed, there are at most $d^{s-1}$ possible values of the remaining $W$: the last radical must be the negative sum of the others in this subsum. Each nonzero such integer has $O_{r,\epsilon}(Z^\epsilon)$ factorizations $H^a L^b=W$ in the box, by the divisor bound. Summing over the bounded number of subsets and positions gives $O_{r,\epsilon}(Z^{m-4+\epsilon})$. For the lower bound, take three coordinate pairs $(H,L),(H,4L),(H,9L)$ with $1\le H\le Z$ and $1\le L\le Z/9$. The three radicals can be chosen in the ratio $1:2:-3$. The other pairs can be chosen freely after excluding equal values of $W$, which removes at most $O_{r,\epsilon}(Z^\epsilon)$ choices per forbidden value.

### The contribution of repetitions

Write $Z$ as a positive integer and let $E(Z)$ count ordered positive pairs of pairs with equal monomial values. Coprimality of $a,b$ gives the parametrization $H=k x^b$, $H'=k y^b$, $L=\ell y^a$, $L'=\ell x^a$ with $\gcd(x,y)=1$. Group by the larger of $x,y$ to obtain

```math
E(Z)=Z^2+2\sum_{2\le j\le Z^{1/a}}\varphi(j)
              \lfloor Z/j^a\rfloor\lfloor Z/j^b\rfloor
 =\left(2\frac{\zeta(2r)}{\zeta(2r+1)}-1\right) Z^2+O_r(Z).
```

Indeed the errors from the floors are $O_r(Z)$ since $b\ge3$, and the tail after extending the main sum is $O_r(Z^{3/(r+1)})$. For each positive collision, precisely eight of the sixteen sign patterns preserve equality, since precisely one exponent is odd. Disjoint pairs of equality constraints account for $O_r(Z^{m-4})$ vectors. For two constraints sharing a position there are three equal values; each fixed nonzero value has $O_{r,\epsilon}(Z^\epsilon)$ representations, so this overlap contributes $O_{r,\epsilon}(Z^{m-4+\epsilon})$ as well. Combining the union of pair coincidences with the distinct-value estimate gives

```math
\#\{\boldsymbol\xi:\Delta(\mathbf W)=0,\ 1\le|\xi_i|\le Z\}
  =8\binom{s}{2}(2Z)^{m-4}E(Z)+O_{r,\epsilon}(Z^{m-4+\epsilon}).
```
