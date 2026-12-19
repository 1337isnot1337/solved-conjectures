# A Mahler lower bound from pooled signed residue orders

Let $`\alpha`$ be a nontorsion reciprocal algebraic unit, $`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$, $`n=[F:\mathbb Q]`$ and $`L=\log M(\alpha)`$. The nonidentity element of $`\mathop{\mathrm{Gal}}(E/F)`$ sends $`\alpha`$ to its inverse. The statements hold for every archimedean signature.

Fix $`0<\delta\le1`$. Suppose at least $`\delta n`$ distinct prime ideals $`\mathfrak p`$ of $`F`$ have norm $`Q\le X`$, are unramified in $`E/F`$ and satisfy
```math
   \gcd(h,Q-\chi_{\mathfrak p})\ge H ,
   \qquad \chi_{\mathfrak p}=
   \begin{cases}1&\text{if split},\\-1&\text{if inert}.\end{cases}
```
Here $`h\ge1`$ is an integer and $`H\ge1`$. Then
```math
        L\ \ge\ c_\delta\,\frac{n H^2\log(2X)}{h(X+1)^2}.
        \tag{1}
```
In particular $`h=H=1`$ gives a degree-independent positive lower bound if $`X\le C\sqrt{n\log(2n)}`$. For $`H=h`$ the cutoff grows to $`C\sqrt{hn\log(2n)}`$; the trace prime ideals may be dispersed over different rational primes and may all be inert. In the latter case their norms in $`E`$ are $`Q^2`$. For the cutoff conclusion split at $`X=\sqrt n`$: below it the factor $`n\log(2X)/(X+1)^2`$ is bounded below, and above it $`\log(2X)\gg\log(2n)`$.

Silverman stated a small-prime ideal criterion for the field of the generator and developed the auxiliary-polynomial method for averages over powers. The signed periods here come from the norm-one residue group at a trace prime. The bound pools them in a single integer norm and permits arbitrary finite starting exponents. The earlier single-prime estimates retain finer information on a given Frobenius operator. [Silverman, *Small Salem numbers, exceptional units, and Lehmer's conjecture*, Section 2](https://doi.org/10.1216/rmjm/1181072040). [Silverman's auxiliary-polynomial method](https://doi.org/10.5802/jtnb.820). [Single-prime ramification weights](ramification-weighted-residue-orders.md). [Frobenius and residue embeddings](residue-embeddings-and-the-spectrum-of-reciprocal-units.md).

## A finite inequality including higher residue powers

Take any set $`A`$ of $`J\ge2`$ distinct integers. For an integer $`m\ge1`$ write
```math
 \nu_m(A)=\#\{\{a,b\}\subset A:a\ne b,\ m\mid a-b\},\qquad
 D(A)=\sum_{\{a,b\}\subset A,\ a\ne b}|a-b|.
```
At a prime $`\mathfrak p\mid p`$ of $`F`$, let $`e_F`$ be its absolute ramification index and $`e_{\rm rel}`$ its relative ramification index in $`E/F`$. Write $`e=e_F e_{\rm rel}`$ and define $`s_{\mathfrak p}`$ by
```math
 s_{\mathfrak p}=
 \begin{cases}
 Q-1 & \text{if split},
 \\ Q+1 & \text{if inert},
 \\ \gcd(2,Q-1)&\text{if ramified}.
 \end{cases}
```
Set $`u_{-1}=0`$, $`u_0=1`$ and $`u_{k+1}=\min(pu_k,u_k+e)`$. For any finite set $`S`$ of trace primes,
```math
 \sum_{\mathfrak p\in S}
 \frac{2\log Q}{e_{\rm rel}}\sum_{k\ge0}
 (u_k-u_{k-1})\,\nu_{s_{\mathfrak p}p^k}(A)
 \ \le\ nJ\log J+D(A)L .                              \tag{2}
```
The inner sum is finite. At any unramified trace prime giving a positive term, $`Q\le1+\max A-\min A`$; including every finite prime therefore still uses finitely many terms. The relative splitting and absolute ramification data suffice to evaluate the left side, without reducing a chosen generator. If its exact residue order is known, it can replace $`s_{\mathfrak p}`$.

Indeed every reduction of $`\alpha`$ in a place above $`\mathfrak p`$ satisfies $`\overline\alpha^{s_{\mathfrak p}}=1`$. At a split place it belongs to $`\mathbb F_Q^\times`$. At an inert place it has norm one in $`\mathbb F_{Q^2}^\times`$. At a ramified place the relative involution acts trivially on the residue field and sends the unit to its inverse. Normalize the upstairs discrete valuation by $`v(p)=e`$. The binomial theorem gives
```math
 v((1+y)^p-1)\ \ge\ \min\{v(y)+e,pv(y)\}\qquad(v(y)\ge1).
```
Thus a difference divisible by $`s_{\mathfrak p}p^k`$ contributes at least $`u_k`$ to $`v(1-\alpha^{|a-b|})`$. Summing the nested increments avoids double counting. Both split places have residual degree one over $`\mathbb F_Q`$; the single inert place has residual degree two and the single ramified place has residual degree one. This gives exactly $`2\log Q/e_{\rm rel}`$ times the displayed integer for the local lower bound on the logarithm of the absolute norm.

The polynomial $`V_A(X)=\prod_{a<b,\ a,b\in A}(1-X^{b-a})`$ has degree $`D(A)`$. On $`|X|=1`$ its modulus is that of the Vandermonde determinant on the sites $`X^a`$ and hence is at most $`J^{J/2}`$ by Hadamard. The maximum modulus bound applied on the disk to this polynomial and its reversal gives
```math
       |V_A(z)|\le J^{J/2}\max(1,|z|)^{D(A)}.
```
As $`\alpha`$ is nontorsion, $`V_A(\alpha)`$ is a nonzero algebraic integer. Multiplying the upper bound across its $`2n`$ labelled embeddings and comparing the local lower bounds proves (2).

### The contribution of real inverse pairs

There is a sharper upper bound in (2) if at least $`r\ge1`$ inverse pairs consist of real roots and the integers in $`A`$ have the same parity. Put $`m_{ab}=|a-b|`$. Replace its right side by
```math
 (n-r)J\log J+D(A)L+
       2r\sum_{\{a,b\}\subset A,\ a\ne b}
           \log(1-\exp(-m_{ab}L/r)).                    \tag{4}
```
To see this, let $`\ell_i>0`$ be the expanding absolute logarithm in each of $`r`$ chosen real pairs. The two factors of $`V_A`$ at such a pair, in absolute value, contribute exactly $`m_{ab}\ell_i+2\log(1-e^{-m_{ab}\ell_i})`$ per difference to the log norm, since $`m_{ab}`$ is even. Use the previous upper bound on all other pairs. The function $`v\mapsto\log(1-e^{-m_{ab}v})`$ is increasing and concave for $`v>0`$ and $`\sum_i\ell_i\le L`$. Jensen's inequality gives (4). No restriction on the unselected conjugates is required.

## Common divisors across different local periods

Use $`A=\{0,h,\ldots,(J-1)h\}`$, for which $`D(A)=hJ(J^2-1)/6`$. The contribution of a modulus $`s`$ counts all index differences divisible by $`m=s/\gcd(h,s)`$. It equals
```math
 H_J(m)=uJ-mu(u+1)/2,\qquad
 u=\lfloor(J-1)/m\rfloor .
```
If $`m\le J/4`$ then $`H_J(m)\ge J^2/(8m)`$: the index differences through $`J/2`$ alone suffice. On the selected primes one has $`m\le (Q+1)/H`$. Choose $`J=\lceil K(X+1)/H\rceil`$ where $`K\ge4`$ will depend only on $`\delta`$. Since $`H\le X+1`$, this gives $`J\ge K`$ and $`J\le2K(X+1)/H`$. For $`2\le Q\le X`$ one has $`\log Q/(Q+1)\ge\log(2X)/(4(X+1))`$, by the single maximum of this function and its two endpoint values. Using only the first residue level in (2) now gives the lower bound
```math
      \frac{\delta n J^2 H\log(2X)}{16(X+1)}
```
on its left side. Its ratio to $`nJ\log J`$ exceeds two upon taking $`K`$ sufficiently large: $`JH/(X+1)\ge K`$ and $`\log J\le\log(2K(X+1))`$. Subtract the archimedean term in (2) and divide by $`D(A)\le hJ^3/6`$ to obtain (1).

In weighted form, let $`h=1`$ and assume $`L\to0`$ along a sequence. Then for every fixed $`C>0`$,
```math
 \frac{1}{\sqrt{n\log(2n)}}\!
 \sum_{\substack{\mathfrak p\ {\rm unramified\ in}\ E/F
 \\ Q\le C\sqrt{n\log(2n)}}}
          \frac{\log Q}{Q-\chi_{\mathfrak p}}
       \ \longrightarrow\ 0 .                           \tag{3}
```
In fact $`n\to\infty`$ by Northcott. Take $`J=\lceil K\sqrt{n\log(2n)}\rceil`$ for arbitrary fixed $`K>4(C+1)`$. Estimate the first levels of (2) by $`H_J(s)\ge J^2/(8s)`$. After normalizing as in (3), the upper bound is $`O(1/K)+O(KL)`$, with absolute implied constants for large $`n`$. First pass to the limsup and then send $`K`$ to infinity. The argument also permits ramified primes with weight $`(\log Q)/(2s_{\mathfrak p})`$ on this scale.

## A certificate using only norms through 85

Take Lehmer's Salem polynomial $`P=X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1`$. Its trace field has degree five. Each endpoint has absolute value one, so $`(\alpha+\alpha^{-1})^2-4`$ is a unit and $`E/F`$ is unramified at every finite place. Use $`h=2`$, $`J=43`$; thus $`D(A)=26488`$. The following are the norms of the trace primes contributing to the certificate, listed with multiplicities separately by sign:
```math
 \begin{aligned}
 Q_{\rm split}&:\quad32,23,47,59,67,71,79,83,
 \\ Q_{\rm inert}&:\quad3,81,25,49,13,29,31,37,47,53,67,71 .
 \end{aligned}
```
The [exact PARI/GP verifier](verify_pooled_signed_residue_orders.gp) obtains these lists from the maximal orders of the two fields. It computes the integer $`D_0`$ whose logarithm is the left side of (2), retaining the weaker valid increments $`u_k-u_{k-1}=1`$ via the lower bounds $`v(1-\alpha^{s_{\mathfrak p}p^k})\ge k+1`$. The result has 1,988 decimal digits and satisfies the integer comparison
```math
                  D_0\,20^{26488}>43^{215}\,23^{26488}.
```
It follows that every nontorsion norm-one unit generating this extension has measure greater than $`23/20`$. The same bound holds for any other reciprocal unit of degree ten having these local splitting counts. The bound also certifies that Lehmer's number generates the positive logarithmic unit lattice of its Salem field: any proper power of a positive primitive unit would have square root at least $`23/20`$, whereas direct evaluation of the polynomial gives its Salem root below $`(23/20)^2`$. The signed prime data in (1) or (2) need not give a uniformly positive surplus for fields of increasing degree. That surplus is the missing input to a general lower bound.

In every signature with at least one real inverse pair, using (4) with $`J=37,h=2,r=1`$ gives the stronger bound
```math
                            M(\alpha)>101/86 .
```
Only norms through 73 are required here. Let $`D_1`$ be the 1,304-digit local integer computed as before at this shorter length. At $`z=101/86`$ the verifier checks exactly that
```math
           37^{148}\prod_{m=1}^{36}
                  (z^{2m}+z^{-2m}-2)^{37-m} \lt D_1.
```
The left side at $`z=M(\alpha)`$ is precisely the exponential of (4), and it increases strictly for $`z>1`$. The rational threshold is approximately $`1.174419`$, compared to Lehmer's number $`1.176281\ldots`$. This certificate remains valid for any other extension with the displayed local counts through norm 73 and the same degree and real-pair hypothesis.

## A subplastic Salem family without any small trace prime ideals

For each sufficiently large integer $`Y`$ there is an irreducible Salem polynomial of degree $`2n`$, with measure below the plastic number, for which its trace field has **no prime ideal of norm at most $`Y`$**. One can take $`Y\ge(1-o(1))\log(2n)`$. In particular all residue embedding counts $`r_F(p,j)`$ vanish simultaneously for $`p^j\le Y`$.

Write $`c=\mathop{\mathrm{lcm}}(360,1,\ldots,Y+1)`$, $`h=c+6`$, $`f=X^3-X-1`$ and $`f^*=1-X^2-X^3`$. The Coxeter polynomial $`P_h=(X^h f-f^*)/(X-1)`$ at $`h=6`$ equals $`\Phi_{30}`$. At the chosen $`h`$, the full cyclotomic factor is still $`\Phi_{30}`$ since $`h+2\equiv8\bmod360`$. The quotient $`G=P_h/\Phi_{30}`$ is the irreducible Salem factor at this index, and its expanding root tends from below to the plastic number. Subtraction gives the integral polynomial identity
```math
       G-1=X^6 f(X)\frac{X^c-1}{(X-1)\Phi_{30}(X)}.
```
Its degree is $`2n=c`$ and the prime number theorem gives $`\log c=(1+o(1))Y`$. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollaries 1.2–1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf). [The prime-period comparison at the spherical index](when-square-roots-of-toral-fixed-point-counts-are-dynamical.md#finite-unramifiedness-and-the-size-of-the-first-failure).

For $`Q=p^j\le Y`$, both $`Q-1`$ and $`Q+1`$ divide $`c`$, and $`p\mid c`$. At any root of unity of order dividing one of $`Q\pm1`$ in characteristic $`p`$, the numerator $`X^c-1`$ thus vanishes to order at least $`p`$. The denominator has multiplicity strictly less than $`p`$. Indeed $`\Phi_{30}(1)=1`$; it is separable away from $`2,3,5`$ and at those primes is respectively $`\Phi_{15}`$, $`\Phi_{10}^2`$, $`\Phi_6^4`$ after reduction. Consequently $`G=1`$ at every such root. If there were any residue embedding $`\mathcal O_F\to\mathbb F_Q`$, its trace value $`t`$ would admit a root $`z`$ of $`z^2-tz+1`$ in the algebraic closure. Frobenius would fix it or send it to its inverse. But $`z`$ must be a root of $`G`$, contradicting the evaluation just proved. This reasoning includes primes dividing the index of the trace order.

For these fields, no choice of sites of diameter at most $`Y-1`$ makes the left side of (2) exceed $`nJ\log J`$ once $`Y`$ is large. Indeed an unramified contribution requires $`Q\le Y`$. Every relatively ramified trace prime divides $`(t^2-4)`$, whose absolute norm is $`|G(1)G(-1)|=c-1`$. Every rational prime divisor of this integer exceeds $`Y`$. Thus only its zeroth depth can contribute, and the entire ramified charge is at most $`\binom{J}{2}\log(c-1)`$. Since $`J\le Y`$ and $`n=c/2`$, this is $`o(nJ\log J)`$, uniformly over the sites. Even (4) cannot exclude a preassigned $`L_0>0`$ on such sites: the family has one real pair, and the negative correction at that $`L_0`$ is at worst $`2\binom J2\log(1-e^{-L_0})`$. The family quantifies the required growth in the testing window while its measures stay bounded away from one.
