# The median cyclotomic resultant at the degree of the input

Let $`P`$ be a monic irreducible integral polynomial of degree $`d`$ with $`0<H=\log M(P)\le B`$. Put $`R_q=|\mathop{\mathrm{Res}}(P,\Phi_q)|`$. These are positive integers. Over the orders $`d/4\le\varphi(q)\le d`$, let $`m_d(P)`$ be a median of $`\log R_q/\varphi(q)`$. Then, uniformly in $`P`$,

```math
                        |m_d(P)-H|\ll_B\frac{\log(3d)}{\sqrt d}.         \tag{1}
```

This includes every reciprocal signature, with any number of expanding conjugates and with possible torsion quotients among conjugates. The error is $`o(H)`$ by Dobrowolski. Consequently the full Lehmer gap is equivalent to a positive uniform lower bound on this median in all sufficiently large degrees below one fixed positive ceiling $`B`$. For the reduction, a polynomial of measure below two has unit leading and nonzero endpoint coefficients after removal of monomials, and its measure is a product of the measures of its irreducible factors. Small degrees are covered by Northcott finiteness. The missing lower bound asks for exponential growth in $`\varphi(q)`$ at a majority of these orders. The integrality bound $`R_q\ge1`$ by itself supplies zero after taking logarithms. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

The orders in (1) also control comparison with compact polynomials over residue rings. Form the single integral polynomial

```math
 E_T(X)=\prod_{\varphi(q)\le T}\Phi_q(X)^{\lfloor T/\varphi(q)\rfloor},
 \qquad N_T=\deg E_T,\qquad c=\frac{\zeta(2)^2\zeta(3)}{2\zeta(6)}.
```

This is the least common multiple of all monic cyclotomic products of degree at most $`T`$. At $`T=d`$ one has

```math
 \big(c-\tfrac12-o_B(1)\big)d^2H
 \le \log|\mathop{\mathrm{Res}}(P,E_d)|
 \le \big(c+o_B(1)\big)d^2H.                                          \tag{2}
```

Let $`g`$ be the positive gcd of the coefficients of the remainder of $`E_d`$ on division by $`P`$. For each prime $`p`$, let $`a_p`$ be the largest integer such that some cyclotomic product of degree $`d`$ agrees with $`P`$ modulo $`p^{a_p}`$, permitting zero. The compact model may depend on the prime and may have repeated factors. Then

```math
              \sum_p a_p\log p\le\log g\le(c+o_B(1))dH .                \tag{3}
```

In particular, along any sequence of measures tending to one, the primes admitting even one such model have total logarithmic weight $`o(d)`$ across all primes. Within any fixed interval $`[ad,bd]`$ with $`0<a<b`$ their proportion tends to zero. These are extra arithmetic restrictions on the many models matching the initial archimedean power sums. [Counting products with a specified prefix](counting-compact-products-with-prescribed-salem-power-sums.md).

## A bound uniform over subsets of orders

Take any set $`S`$ of orders with $`\varphi(q)\le T`$, $`T\ge1`$, and let $`Q=\prod_{q\in S}\Phi_q`$, $`N=\deg Q`$. A squarefree product is essential in this step. Write $`U=3d(T+1)`$. There is a set $`J`$ of at most $`d/2+2`$ orders, depending only on $`P,T`$, such that, for all $`S`$,

```math
 \sum_{q\in S}(\log R_q-\varphi(q)H)\ll_B\sqrt{dN}\log U .             \tag{4}
```

If $`S\cap J`$ is empty the same estimate holds in absolute value. The empty set contributes zero. The number of orders with totient at most $`x`$ is asymptotic to $`Ax`$, where $`A=\zeta(2)\zeta(3)/\zeta(6)`$, hence $`N\ll T^2`$. [Bateman, *The distribution of values of the Euler function*](https://doi.org/10.4064/aa-21-1-329-345).

For a conjugate $`z_i`$ put $`w_i=z_i/\max(1,|z_i|)^2`$. For $`|\xi|=1`$ there is an exact identity $`|z_i-\xi|=\max(1,|z_i|)|1-w_i\overline\xi|`$. Choose $`\rho=1-U^{-20}`$. For any list $`W`$ in the closed unit disk put

```math
       I(W)=\sum_{j\ge1}\frac{\rho^j}{j}
                  \left|\sum_{w\in W}w^j\right|^2 .
```

For the reflected conjugates one has $`I(W)\ll_B d\log U`$. Indeed the integral nonzero discriminant gives the off-diagonal bound $`-\sum_{i\ne k}\log|1-w_i\overline{w_k}|\le 2(d-1)H`$ by the reflection inequality. Smoothing costs at most $`-d(d-1)\log(\rho)/2`$ since $`|1-\rho x|^2\ge\rho|1-x|^2`$ on the closed disk. The diagonal costs at most $`d\log(1/(1-\rho))`$. Expanding the logarithm proves the bound. The distinct roots $`Z`$ of the monic integral $`Q`$ give $`I(Z)\ll N\log U`$ by the same argument with zero height, since $`N\ll T^2`$. [Reflected discriminant and the Fourier series](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#reflected-roots-and-the-trace-upper-bound).

By Cauchy–Schwarz the smoothed cross sum $`\sum_{i,\xi}\log|1-\rho w_i\overline\xi|`$ has absolute value at most $`\sqrt{I(W)I(Z)}`$. The unsmoothed sum is bounded above by this upper bound minus $`dN\log(\rho)/2`$, giving (4). Mark an order if a primitive root is within $`U^{-8}`$ of some $`w_i`$. The estimate $`q\le2\varphi(q)^2`$ follows from the prime-power formula for the totient. Distinct roots of orders at most $`2T^2`$ have arguments in turns separated by at least $`1/(4T^4)`$ on the circle. Consequently one reflected conjugate marks at most one root. Complex conjugate pairs mark the same order, and any real conjugate can only mark one of the orders one and two by symmetry and uniqueness. This gives the claimed bound on $`|J|`$. At unmarked roots the relative change from smoothing has modulus at most $`U^{-12}`$, so the error in the sum of logarithms is $`O(dN U^{-12})`$. This proves both signs of (4) off the marked set.

## A global count of exceptional cyclotomic norms

The same subset estimate bounds the number of exceptional orders **over every positive integer**, without an upper bound on $`H`$. Fix $`0<\epsilon<1`$, and let $`r_2`$ be the number of nonreal conjugate pairs. Put $`L=\log(3d)`$ and $`D=\sqrt d\,L^4/(\log L)^3`$. Then

```math
 \begin{aligned}
 \#\{q:\log R_q>(1+\epsilon)\varphi(q)H\}&\ll_\epsilon D,
 \\ \#\{q:\log R_q<(1-\epsilon)\varphi(q)H\}&\le r_2+2+O_\epsilon(D).
 \end{aligned}
```

In particular the number of positive integers $`q`$ for which $`\Phi_q(\alpha)`$ is a unit in the field of any nonzero nontorsion algebraic integer $`\alpha`$ of degree $`d`$ is at most $`d/2+o(d)`$ uniformly. The same bound holds for the number of $`q`$ such that $`\alpha^q-1`$ is a unit, by factorization. Silverman studied this count in connection with Lehmer's question. Stewart's Theorem 1.2 gives the earlier upper bound $`O_\epsilon(d^{1+(\log 2+\epsilon)/\log\log(d+2)})`$ for the lower tail. His Theorem 1.1, an individual estimate valid for large order, is an input here. [Silverman, *Exceptional units and numbers of small Mahler measure*](https://doi.org/10.1080/10586458.1995.10504309). [Stewart, *Exceptional units and cyclic resultants, II*, Theorems 1.1 and 1.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf#page=3).

Indeed, by that individual theorem all exceptional $`q`$ are at most $`C_\epsilon d^4`$, increasing the constant for small degrees. Take $`T=C_\epsilon d^4`$ in the subset proof. It gives $`I(W)\ll d(\log U+H)`$ with an absolute constant, as the discriminant term contributes at most $`2(d-1)H`$. The set of marked orders has size at most $`r_2+2`$ by the conjugate-pair argument. Apply the subset bound to the entire high tail and then to the unmarked low tail. For the degree $`N`$ of either product the common sign gives

```math
         \epsilon NH \ll_\epsilon \sqrt{d N(L+H)L}.
```

If a set has $`s`$ distinct orders, their total totient cost is at least $`c_0s^2`$ for an absolute $`c_0>0`$. Indeed there are only $`O(x)`$ orders of cost at most $`x`$ by Bateman. Consequently each of the two sets has $`s\ll_\epsilon \sqrt{d(L+H)L}/H`$. This is decreasing in $`H>0`$, and substituting Dobrowolski's lower bound proves the stated estimates. The weighted degree bound before counting also constrains the cost of the exceptional orders that survive deletion of the marked set. The result supplies an upper bound on the number of units. It leaves open whether a sequence with $`H\to0`$ must produce enough units, or sufficiently large nonunit norms, to contradict the bounds.

## Recovering the measure without identifying the exceptional orders

The number of orders in $`d/4\le\varphi(q)\le d`$ is $`(3A/4+o(1))d`$. Half this quantity exceeds $`d/2`$ by a fixed positive multiple of $`d`$ because $`A>4/3`$. Apply (4) to the orders with positive deviations and separately to the unmarked orders with negative deviations. Each sum of absolute deviations is $`O_B(d^{3/2}\log(3d))`$ since $`N\ll d^2`$. An order whose normalized deviation exceeds $`C\log(3d)/\sqrt d`$ in magnitude costs at least $`C\sqrt d\log(3d)/4`$ in the corresponding sum. Thus exceptions on the high side number at most $`O_B(d/C)`$, and exceptions on the low side at most $`d/2+2+O_B(d/C)`$. Choose a sufficiently large fixed $`C=C_B`$. Each side contains fewer than half the orders. This proves (1) for either central order statistic, including both medians when the count is even.

The median in (1) is stable under removing the entire part of each norm supported on a prescribed prime set $`\mathcal P_d`$ with $`\sum_{p\in\mathcal P_d}\log p=o(\log d\log\log d)`$. The primes may depend on $`P`$. In particular their product may exceed every fixed power of $`d`$. This permits all primes up to $`o(\log d\log\log d)`$. The degree argument below also permits the removal of primes that divide the particular sample order.

## Removing every prime that divides the order

For each sample discard **all** prime powers in $`R_q`$ at primes dividing $`q`$. These primes can vary with the sample. The median of the remaining normalized logarithms still satisfies (1), even after simultaneously deleting the prescribed small-prime part above. Thus the integer norm may everywhere be replaced by the part supported on primes where the residue root has **exact order $`q`$**.

Set $`Y=\sqrt d\log(3d)`$. For $`q=mp^s`$ with $`p\nmid m`$ and $`s\ge1`$, only roots of residual order $`m`$ can contribute to $`v_p(R_q)`$. For such a root $`\alpha`$ in a local field, normalize $`v(p)=1`$ and put $`1+u=\alpha^{mp^{s-1}}`$. Its contribution is exactly

```math
       v(\Phi_{mp^s}(\alpha))=v\!\left(\frac{(1+u)^p-1}{u}\right).
```

Indeed, in the quotient of $`X^{mp^s}-1`$ by $`X^{mp^{s-1}}-1`$ the factors for proper divisors of $`m`$ are units at $`\alpha`$. The terms with smallest possible valuation on expanding the right side are $`p`$ and $`u^{p-1}`$. A contribution exceeding one therefore requires $`v(u)=1/(p-1)`$. The ramification index of $`\mathbb Q_p(\alpha)`$ is then divisible by $`p-1`$, and its residue degree is a multiple of $`\mathop{\mathrm{ord}}_m(p)`$, taking order one for $`m=1`$. Distinct residual orders require distinct irreducible factors over $`\mathbb Q_p`$. Each exceptional order $`m`$ therefore uses at least $`(p-1)\mathop{\mathrm{ord}}_m(p)`$ of the total local degree $`d`$. By multiplicativity of the totient and geometric growth of the prime-power totients, it can affect at most five samples $`mp^s`$ in the window.

For $`p\le Y`$ put $`F_p=\lfloor\log d\log\log d/(20\log p)\rfloor`$, for sufficiently large $`d`$. For every $`1\le j\le F_p`$ the integer $`p^j-1`$ has at most $`d^{1/10}`$ divisors for large $`d`$. Indeed the primes up to $`\sqrt{\log d}`$ contribute $`O(\sqrt{\log d}\log\log d)`$ to the logarithm of the divisor count. The larger primes have at most $`(\log d)/10`$ factors with multiplicity, so contribute at most $`(\log 2)(\log d)/10`$. Summing this divisor count over all $`p\le Y`$ and $`1\le j\le F_p`$ bounds the number of possible samples with small multiplicative order by $`d^{3/5+o(1)}`$, counting the possible exponents $`s`$. For the larger orders the local degree bound and partial summation of Chebyshev's prime estimate give at most

```math
    O\!\left(\frac{d}{\log d\log\log d}
        \sum_{p\le Y}\frac{\log p}{p-1}\right)
       = O\!\left(\frac{d}{\log\log d}\right)
```

samples with any contribution exceeding one. Discard these exceptional samples. For all remaining samples the sum of the removed logarithms over $`p\le Y`$ is at most $`5d\sum_{p\le Y}\log p=O(d^{3/2}\log d)`$. Each of the $`d`$ local roots accounts for at most one residual order and at most five exponents.

A prime $`p>Y`$ dividing both $`q`$ and $`R_q`$ also divides $`R_m`$, and $`\varphi(m)\le T=d/(Y-1)`$. Applying (4) to the entire pool of orders for this $`T`$ bounds $`\sum_m \log R_m`$ by $`O_B(T^2+\sqrt d\,T\log(3d))`$. Division by $`\log Y`$ bounds the number of distinct pairs $`(p,m)`$ by $`O_B(d/\log d)`$, even counting all eligible $`m`$. Discard their at most five samples apiece. Altogether the number of discarded samples is $`o_B(d)`$, and the remaining total logarithmic loss has the same order as the deviation budget in (4) at $`T=d`$. Markov's inequality at the original normalized threshold and the same strict-majority margin prove (1) after removing the primes dividing the order.

For the prescribed set $`\mathcal P_d`$, a prime divisor of $`R_q`$ requires a residue root of order $`m=q/p^{v_p(q)}`$, now including exponent zero. The number of candidate exponents in the window stays bounded. Use the same $`F_p`$ and divisor bound even for $`p>Y`$. The bound on $`\sum\log p`$ ensures that $`F_p\to\infty`$ uniformly on this set. All $`m`$ with $`\mathop{\mathrm{ord}}_m(p)\le F_p`$ occur among the divisors of $`p^j-1`$ for $`1\le j\le F_p`$. The numbers of primes and of indices $`j`$ are polylogarithmic in $`d`$, so these affect $`d^{1/10+o(1)}`$ samples in total. For each remaining residual order, a distinct irreducible residue factor uses degree greater than $`F_p`$. Even without any ramification this bounds the number of affected samples by $`O(d\sum_{p\in\mathcal P_d}\log p/(\log d\log\log d))=o(d)`$. This proves the assertion about simultaneous removal and preserves the density below. All little-oh statements for prescribed sets are along sequences satisfying their displayed log-weight condition.

Write $`R_q^{\rm prim}`$ for the remaining norm after removing only primes dividing $`q`$. On a fraction at least $`1-2/(3A)-o_B(1)`$ of the testing window one has $`\log R_q^{\rm prim}=(1+o_B(1))\varphi(q)H`$. Indeed choose a relative tolerance tending to zero sufficiently slowly that its product with $`H`$ dominates $`\log(3d)/\sqrt d`$ uniformly, using Dobrowolski. The deviation budgets above then cost $`o_B(d)`$ samples outside the $`d/2+2`$ archimedean marks. In particular, more than 65 percent of the orders have a prime ideal at which the reduction of $`\alpha`$ has that exact order for sufficiently large $`d`$. The lower bound for the mass of these prime ideals still contains $`H`$.

There is an arithmetic consequence using just one prime divisor per order. If, on a positive fraction of these orders, $`R_q`$ has a prime divisor $`p\nmid q`$ with $`\mathop{\mathrm{ord}}_q(p)\log p\ge\eta\varphi(q)`$, then $`H\ge\eta-o_B(1)`$ for a fixed fraction and $`\eta>0`$. Indeed a prime ideal above $`p`$ in $`\mathbb Q(\zeta_q)`$ dividing $`P(\zeta_q)`$ has norm $`p^{\mathop{\mathrm{ord}}_q(p)}`$. Applying the positive-deviation estimate to this subset proves the conclusion. The near-linear period results for scalar colorings instead select factors of residue degree one in the real cyclotomic subfield. [Period norms and their scalar parts](a-near-linear-period-bound-for-primitive-scalar-colorings.md).

There is a smaller **existence certificate** for the gap. At the native window put $`k=\lceil(\log(3d))^3\rceil`$. Among all sets of $`k`$ distinct orders in this window, take the maximum of $`\sum_{q\in S}\log R_q'/\sum_{q\in S}\varphi(q)`$ with both prime removals above. It equals $`H+O_B(1/\sqrt{\log(3d)})`$ as $`d\to\infty`$. Indeed (4) bounds every such ratio from above by $`H+O_B(\log(3d)/\sqrt k)`$ since the total degree lies between $`kd/4`$ and $`kd`$. The median supplies $`k`$ orders within $`O_B(\log(3d)/\sqrt d)`$ of $`H`$ from below. Thus proving a fixed positive lower bound for **one suitably chosen set of polylogarithmically many orders per input** suffices for full Lehmer.

The larger window $`T\le q\le2T`$, $`T=d(\log(3d))^3`$, admits a **single prime-period certificate**. At each prime $`q`$ in it the upper side of (4), with $`N=q-1`$, gives $`\log R_q/(q-1)\le H+O_B(1/\sqrt{\log(3d)})`$. There are $`\asymp T/\log T`$ such primes by the prime number theorem, more than the entire exceptional low tail for any fixed relative tolerance. Hence for at least one of them $`\log R_q\ge(q-1)H/2`$. If $`P`$ is a unit polynomial with integral companion matrix $`A_P`$, the toral automorphism it defines has exactly $`R_1(R_q-1)/q`$ distinct orbits of least period $`q`$. Indeed the fixed point counts of its first and $`q`$th iterates are $`|\det(I-A_P)|=R_1`$ and $`|\det(I-A_P^q)|=R_1R_q`$, given by the lattice indices. Also $`\log R_1\ll_B\sqrt d\log(3d)`$ by (4). Thus full Lehmer is equivalent to finding, per input in large degree under a bounded ceiling, **one prime $`q`$ in this window with at least $`e^{\eta q}`$ distinct orbits of least period $`q`$**, for an absolute $`\eta>0`$. This equivalence requires no hypothesis on the number of unit-circle conjugates.

A single order can give zero logarithm even at $`\varphi(q)=d-4`$ on an infinite family of Salem polynomials. Choose primes $`q\equiv29\bmod30`$, let $`h=q+1`$ and $`f=X^3-X-1`$. The polynomial $`P=(X^hf-f^*)/(X-1)`$ is irreducible Salem by the Coxeter classification since $`d=h+2\equiv2\bmod30`$. At primitive $`q`$th roots it takes the same values as $`(Xf-f^*)/(X-1)=(X+1)\Phi_3(X)`$. Both factors have absolute norm one there. For $`X+1`$ use $`\Phi_q(-1)=1`$, and for $`\Phi_3`$ the primitive roots are permuted by cubing. Thus $`R_q=1`$ identically. [Gross, Hironaka and McMullen, Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=3).

## Counting the integer points with small resultant

There is a direct counting statement about the integer points in the cyclotomic multiplicity polytope. For degree $`D=d^2`$, choose uniformly among all monic products $`C=\prod_q\Phi_q^{x_q}`$ of exact degree $`D`$, so $`x_q\in\mathbb Z_{\ge0}`$ and $`\sum_q\varphi(q)x_q=D`$. Let $`R_q'`$ retain only prime factors not dividing $`q`$ and omit also any prescribed prime set of the logarithmic weight allowed above. For some absolute constants $`a,b>0`$ and all sufficiently large $`d`$ under a fixed height ceiling,

```math
  \frac{\#\{C:\sum_q x_q\log R_q' < aD H\}}
       {\#\{C:\deg C=D\}} \le e^{-b\sqrt D}.
```

The numerator ranges over the same exact-degree products. In particular even the entire face where the resultant is a unit occupies an exponentially small proportion. The bound holds in every reciprocal signature. Its lower threshold contains the actual $`H`$, so a height gap still requires an arithmetic estimate uniform as $`H`$ decreases.

For a proof let $`K=A\zeta(2)`$, $`t=\sqrt{K/D}`$ and $`Z(t)=\prod_q(1-e^{-t\varphi(q)})^{-1}`$. Under the probability measure assigning mass $`e^{-t\deg C}/Z(t)`$, the entries are independent geometric random variables. An order of cost at most $`\sqrt D`$ occurs with probability at least $`e^{-\sqrt K}`$. The totient count gives $`\log Z(t)=(K+o(1))/t`$ and the number of products of exact degree $`D`$ is $`\exp(2\sqrt{KD}+o(\sqrt D))`$. For exact degree one can count all products of degree at most $`D`$ omitting $`\Phi_1`$ and pad each uniquely with $`\Phi_1`$. Omitting this single cost changes the logarithmic generating function by $`O(\log(1/t))`$. [Cyclotomic partitions and the cumulative count](counting-compact-products-with-prescribed-salem-power-sums.md#cyclotomic-products-of-bounded-multiplicity). [Beck and Robins on integer-point enumeration](https://link.springer.com/book/10.1007/978-1-4939-2969-6).

At least $`\eta d`$ distinct orders in the native window satisfy $`\log R_q'\ge\varphi(q)H/2`$ with an absolute $`\eta>0`$ by the preceding estimates. Under the product measure a Chernoff bound shows that fewer than $`\eta e^{-\sqrt K}d/2`$ of them occur with probability at most $`e^{-c d}`$ for an absolute $`c>0`$. Each occurring order contributes at least $`dH/8`$ to the logarithmic mass. Restricting to exact degree and multiplying by $`Z(t)e^{tD}`$ gives the count of the exceptional integer points. Since $`\log Z(t)+tD=2\sqrt{KD}+o(\sqrt D)`$, passage to exact degree costs only $`e^{o(\sqrt D)}`$ in the proportion. The same conclusion with a possibly smaller $`b`$ holds in any subfamily retaining the full leading logarithmic count.

In fact for every fixed $`\gamma>0`$ one may take the mass threshold

```math
      \left(1-\frac{c(P)}{2d\sqrt K}-\gamma\right)D H
```

with a possibly smaller exponential constant $`b_\gamma>0`$. Here $`c(P)`$ counts the conjugates exactly on the unit circle. To prove this, fix small $`u,\epsilon>0`$ and large $`v`$, and consider $`ud\le\varphi(q)\le vd`$. The global raw lower-tail bound excludes at most $`c(P)/2+o_\epsilon(d)`$ orders. The prime-removal proof applies on this fixed annulus: the number of exponents per residual order is $`O_{u,v}(1)`$, the large-prime cutoff now uses $`T=vd/(Y-1)`$, and the other estimates have the same powers of $`d`$. Thus, outside $`o_{u,v,\epsilon,B}(d)`$ further orders, removal costs at most $`\epsilon H\varphi(q)`$, by the summed logarithmic loss and Dobrowolski. At all the remaining orders $`\log R_q'\ge(1-2\epsilon)H\varphi(q)`$.

Put all cheaper orders of cost below $`ud`$ into the exceptional set, increasing its size $`s`$ by $`O(ud)`$. For $`0<\theta<1`$ a geometric multiplicity of cost $`w`$ satisfies
```math
        \mathbb E e^{\theta t w x_q}
          =\frac{1-e^{-tw}}{1-e^{-(1-\theta)tw}}
          \le \frac1{1-\theta}.
```
This follows by concavity of $`1-e^{-x}`$. Include all orders above $`vd`$ in the exceptional **degree** as well. The logarithm of their joint moment generating function is at most $`O_\theta((1+v)d e^{-(1-\theta)\sqrt K v})`$ for large $`v`$, by the linear totient count and summing over intervals of length $`d`$. Hence the exceptional degree has log moment generating function at parameter $`\theta t`$ at most $`-s\log(1-\theta)+o_v(1)d`$, where $`o_v(1)\to0`$ as $`v\to\infty`$ for fixed $`\theta`$. Against a degree threshold $`(c(P)/(2d\sqrt K)+\gamma/2)D`$, the exponential Markov bound has a negative exponent of order $`d`$. Indeed $`tD=\sqrt K d`$, $`s\le c(P)/2+O(ud)+o(d)`$, $`c(P)\le d`$, and $`-\log(1-\theta)=\theta+O(\theta^2)`$. First take $`\theta`$ sufficiently small in terms of $`\gamma`$, then $`u`$ small and $`v`$ large. On the complementary event the good orders carry all remaining degree. Taking $`\epsilon`$ small in terms of $`\gamma`$ and passing to exact degree proves the threshold. Thus when $`c(P)=o(d)`$ the surviving exact-order norms supply at least $`(1-\gamma)DH`$ outside an exponentially small proportion, for every fixed $`\gamma>0`$.

For the raw resultants the same count applies at smaller degree budgets. Write $`c(P)`$ for the number of unit-circle conjugates and $`L=\log(3d)`$. It suffices that $`T=\sqrt D`$ satisfy $`T(\log L)^3/(\sqrt d L^4)\to\infty`$ and $`(3A/4)T\ge c(P)`$. Indeed the [global exceptional-order count](only-unit-circle-conjugates-contribute-a-linear-exceptional-order-count.md) leaves a positive fraction of all orders in $`[T/4,T]`$ by totient cost with $`\log R_q\ge\varphi(q)H/2`$. The same independent inclusions and exact-degree argument apply. The distinction between the sampling degree $`D`$ and the input degree $`d`$ matters here. The theorem at $`D=d^2`$ does not give the statement at $`D=d`$.

The companion estimate controls the upper tail under exact-degree sampling as well. [Two-sided concentration of the sampled logarithmic norm](two-sided-resultant-concentration-for-exact-degree-cyclotomic-products.md).

## All compact congruences at once

Split $`E_T`$ into squarefree layers $`Q_j=\prod_{\varphi(q)\le T/j}\Phi_q`$ for $`1\le j\le T`$. Their degrees are $`O((T/j)^2)`$. Partial summation of the totient count gives $`\sum_{\varphi(q)\le x}\varphi(q)\sim Ax^2/2`$. Summing the layers by dominated convergence yields $`N_T\sim cT^2`$. Equation (4), summed with $`\sum_{j\le T}1/j\le1+\log T`$, bounds the total positive error above $`N_T H`$ by $`O_B(\sqrt d\,T\log^2 U)`$.

For the lower bound use the same marked set from the full pool for every layer. Omitting it sacrifices at most $`T(d/2+2)`$ degrees, because each individual order uses at most $`T`$ degrees across all layers. The absolute error for the remainder satisfies the same bound. The omitted resultants are nonzero integers. Their total logarithm is nonnegative. At $`T=d`$ the error is $`o(d^2 H)`$ uniformly by Dobrowolski. This proves (2).

Both prime removals preserve the **entire main term** in (2), including the gain when few conjugates lie exactly on the unit circle. [Dependence on the number of unit-circle conjugates](only-unit-circle-conjugates-contribute-a-linear-exceptional-order-count.md). Precisely, write $`R_q'`$ for the norm stripped of all primes dividing $`q`$ and all primes in $`\mathcal P_d`$ as above. Then

```math
  \sum_{\varphi(q)\le d}\left\lfloor\frac d{\varphi(q)}\right\rfloor
             \log(R_q/R_q')=o_B(d^2H).
```

Fix $`0<\delta<1/4`$. In the window $`\delta d\le\varphi(q)\le d`$ the preceding local arguments apply with $`O_\delta(1)`$ exponents per residual order. The $`o_\delta(d)`$ discarded orders have total degree $`o_\delta(d^2)`$. Applying the upper bound (4) to that subset bounds its whole logarithmic mass by $`o_{\delta,B}(d^2H)`$ using Dobrowolski. At the other orders the aggregate loss is $`O_\delta(d^{3/2}\log d)`$, and every layer weight is at most $`1/\delta`$. For the excluded low-totient tail each layer has degree $`O(\min(\delta d,d/j)^2)`$. Their summed degree is $`O(\delta d^2)`$ and their summed upper errors in (4) are $`O_B(d^{3/2}\log^2 d)`$. Divide by $`d^2H`$, take the upper limit for fixed $`\delta`$, and then let $`\delta`$ tend to zero. In particular the lower bound survives on the exact-order part, even when any prescribed primes of the indicated total weight are omitted.

Finally in $`\mathbb Z[X]/(P)`$, a congruent compact product $`C_p`$ at modulus $`p^{a_p}`$ vanishes modulo that prime power. Since $`C_p`$ divides $`E_d`$ in $`\mathbb Z[X]`$, the same holds for $`E_d`$. Monic division makes this equivalent to divisibility of each remainder coefficient. At a root $`\alpha`$ of $`P`$, $`E_d(\alpha)/g`$ belongs to $`\mathbb Z[\alpha]`$ and is nonzero. Taking its field norm gives $`g^d\mid |\mathop{\mathrm{Res}}(P,E_d)|`$, proving (3). This argument also works at ramified primes and at primes dividing the index of the power order.

More generally put $`k_p=\deg\gcd(P\bmod p,E_d\bmod p)`$. Then $`\sum_p k_p\log p\le\log|\mathop{\mathrm{Res}}(P,E_d)|`$. Multiplication by $`E_d`$ on $`\mathbb Z[X]/(P)`$ has determinant equal to this resultant up to sign. Its cokernel modulo $`p`$ is $`\mathbb F_p[X]/(P,E_d)`$, of dimension $`k_p`$. Hence at least $`k_p`$ Smith factors are divisible by $`p`$. Counting their full valuations at all primes recovers the logarithmic determinant exactly. Along a near-one sequence, for a proportion tending to one of primes in $`[ad,bd]`$ even the **largest common-factor degree with any compact model** is $`o(d)`$ in probability, since it is bounded by $`k_p`$ and the weighted mean of $`k_p/d`$ tends to zero by (2) and the prime number theorem.

This first-layer loss also occurs at fixed positive measure. Fix a noncyclotomic irreducible unit polynomial $`P_0`$ of degree $`k`$, for instance Lehmer's degree-ten polynomial. For every sufficiently large prime $`r`$, $`P=P_0(X^r)`$ is irreducible of degree $`d=kr`$ with $`M(P)=M(P_0)`$. Indeed if $`\beta^r=\gamma`$ for a root $`\gamma`$ of $`P_0`$ and the extension over $`\mathbb Q(\gamma)`$ has degree $`l`$, then $`(N\beta)^r=\gamma^l`$. In the free part of the finitely generated unit group a nonzero coordinate of $`\gamma`$ is prime to every sufficiently large $`r`$, so $`r\mid l`$ and $`l=r`$.

For all but $`O_{a,b,k}(1)`$ primes in $`[ad,bd]`$, $`p\ne r`$ and $`p^j\not\equiv1\bmod r`$ for $`1\le j\le k`$. Only $`O_k(1)`$ classes modulo $`r`$ are excluded in an interval of length $`O_{a,b,k}(r)`$. For large $`r`$ this interval also avoids the fixed discriminant of $`P_0`$. Each residue root of $`P_0`$ has order $`m`$ coprime to $`r`$ and $`\varphi(m)>2k`$. The latter follows because the finitely many orders with $`\varphi(m)\le2k`$ contribute only finitely many prime divisors of $`\mathop{\mathrm{Res}}(P_0,\Phi_m)`$. Exactly one $`r`$th root has order $`m`$; all the others have order $`rm`$, with $`\varphi(rm)>d`$. A residue root of order $`rm`$ can occur only in cyclotomic factors of order $`rm p^s`$ in characteristic $`p`$, all of degree greater than $`d`$. Therefore $`k_p\le k`$ except at the bounded set of primes above. The normalized first-layer mean over this interval tends to zero despite the fixed positive measure. The example uses powers with torsion quotients, whereas (1) and (2) recover their original measure as well.

For the reciprocal family with a long flat moment prefix, a stronger local calculation gives complete cyclotomic divisors of degree at most four at every prime. [Full residue orbits and the degree cost of partial agreement](compact-divisors-at-every-prime-on-a-subplastic-reciprocal-family.md).

The [exact verifier](verify_native_cyclotomic_resultant_pool.gp) checks the degree layers, norm and content, distinct compact lifts at different primes, the residual orders of prime divisors, the first two inclusion moments on exact-degree integer slices, and the normalized resultant samples before and after prime removal on reciprocal and nonreciprocal inputs.
