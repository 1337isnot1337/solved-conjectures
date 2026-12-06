# Only unit-circle conjugates contribute a linear exceptional-order count

Let $`\alpha\ne0`$ be an algebraic integer which is not a root of unity, with minimal polynomial $`P`$, degree $`d`$ and $`H=\log M(P)`$. Write $`c(P)`$ for the number of its conjugates of absolute value exactly one and $`R_q=|N_{\mathbb Q(\alpha)/\mathbb Q}\Phi_q(\alpha)|`$. Put $`L=\log(3d)`$ and $`D_d=\sqrt d\,L^4/(\log L)^3`$. For each fixed $`0<\epsilon<1`$, across **all positive orders** one has

```math
 \begin{aligned}
 \#\{q:\log R_q\le(1-\epsilon)\varphi(q)H\}
     &\le \tfrac12 c(P)+O_\epsilon(D_d),
 \\ \#\{q:\log R_q\ge(1+\epsilon)\varphi(q)H\}
     &\ll_\epsilon D_d .
 \end{aligned} \tag{1}
```

The bounds are uniform in $`H>0`$. For a **nonreciprocal** input both bounds improve to $`O_\epsilon(\sqrt d\log(3d))`$. This applies to Silverman's count of the orders for which $`\Phi_q(\alpha)`$ is a unit, and to the number of orders for which $`\alpha^q-1`$ is a unit. There are nonreciprocal algebraic units of unbounded degree for which *all* orders through $`(\pi/\sqrt3-o(1))\sqrt d`$ satisfy both unit conditions. The result gives no positive absolute lower bound on $`H`$ for reciprocal inputs. [Silverman's counting problem](https://doi.org/10.1080/10586458.1995.10504309). [Stewart, *Exceptional units and cyclic resultants, II*, Theorems 1.1–1.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf#page=3).

## A discriminant bound on radial distances

Let $`P^*(X)=X^dP(1/X)`$. Take $`A=P`$ if $`P^*`$ is proportional to $`P`$, and $`A=PP^*`$ otherwise. In both cases $`A`$ is an integral polynomial with distinct roots, its root set is stable under $`z\mapsto1/\overline z`$, its degree $`D`$ is at most $`2d`$ and $`\log M(A)\le2H`$. In particular the argument allows a nonmonic $`A`$. For each native conjugate $`z`$ set $`r(z)=\min(|z|,|z|^{-1})`$. Then

```math
       \sum_{\substack{P(z)=0\\r(z)<1}}
                 \log\frac1{1-r(z)} \ll d\big(\log(3d)+H\big).           \tag{2}
```

For each distinct two-element orbit of the involution on roots of $`A`$ with $`1/2\le r<1`$, write its members as $`x=ru,\ y=u/r`$ with $`|u|=1`$. In its Vandermonde determinant subtract the row at $`x`$ from the row at $`y`$. Upon division by $`y-x`$ the row has norm at most $`D^{3/2}\max(1,|y|)^{D-1}`$, by the geometric-sum formula in each column. Every unmodified row at $`z`$ has norm at most $`\sqrt D\max(1,|z|)^{D-1}`$. If there are $`h`$ such disjoint pairs, the nonzero integral discriminant and Hadamard's inequality thus give

```math
         1\le |\mathop{\mathrm{disc}}(A)|^{1/2}
              \le D^{D/2+h}M(A)^{D-1}\prod_{\{x,y\}}|x-y|.
```

Here the leading coefficient from the discriminant is included in $`M(A)^{D-1}`$. Since $`|x-y|=(1-r)(1+1/r)\le3(1-r)`$, taking logarithms proves (2). Each pair occurs at most twice when summing over native roots, and each root with $`r<1/2`$ costs at most $`\log2`$.

## Counting the low norms

Fix $`T\ge1`$, $`U=3d(T+1)`$, $`\rho=1-U^{-20}`$. Let $`w=z/\max(1,|z|)^2`$ for each native conjugate. Mark an order $`q`$ with $`\varphi(q)\le T`$ only when a primitive $`q`$th root lies within $`U^{-8}`$ of a native **unit-circle** conjugate. There are at most $`c(P)/2`$ marks because distinct primitive roots across the pool are separated by more than $`2U^{-8}`$ since $`q\le2T^2`$, and conjugate nonreal roots mark the same order. All unit-circle conjugates here are nonreal.

For any set $`S`$ of orders in the pool avoiding these marks, put $`N=\sum_{q\in S}\varphi(q)`$. The subset estimate with the smaller marked set is

```math
 \left|\sum_{q\in S}(\log R_q-\varphi(q)H)\right|
  \ll \sqrt{dN(\log U+H)\log U}+d\big(\log(3d)+H\big).                 \tag{3}
```

Indeed the reflected discriminant and Cauchy–Schwarz bound the smoothed sum of $`\log|1-\rho w\overline{\xi}|`$ over reflected roots and primitive roots $`\xi`$ in $`S`$ by the square-root term. This part applies to every $`S`$ and its one-sided upper bound survives unsmoothing with error $`O(dN U^{-20})`$. At pairs with $`|w-\xi|\ge U^{-8}`$ changing back to the unsmoothed kernel costs $`O(U^{-12})`$ per pair. The aggregate error fits in the square-root term since $`N\ll T^2`$. Each $`w`$ has at most one remaining close partner. At such a pair $`|w|<1`$ and the loss is bounded by $`\log(2/(1-|w|))`$. Summing (2) proves (3). [Subset energy and root spacing](the-median-cyclotomic-resultant-at-the-degree-of-the-input.md#a-bound-uniform-over-subsets-of-orders).

By Stewart's Theorem 1.1 both exceptional sets in (1) are contained in $`q\le C_\epsilon d^4`$. Take this polynomial cutoff for $`T`$, increasing it to at least one. For the unmarked low set $`S`$, its degree satisfies

```math
     N\ll_\epsilon d\left(\frac{(L+H)L}{H^2}+\frac{L+H}{H}\right).
```

For the high set the first term alone suffices, including marked orders. Bateman's totient count $`\#\{q:\varphi(q)\le x\}=O(x)`$ implies $`|S|\ll\sqrt N`$ for any set of distinct orders. Dobrowolski's bound $`H\gg(\log L/L)^3`$ gives (1). If $`P`$ is nonreciprocal it has no conjugate on the unit circle since such a conjugate is common to $`P`$ and $`P^*`$. Smyth's positive lower bound on $`H`$ gives the asserted $`O_\epsilon(\sqrt d L)`$. [Bateman's totient count](https://doi.org/10.4064/aa-21-1-329-345). [Dobrowolski's estimate](https://doi.org/10.4064/aa-34-4-391-401). [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169).

## Degree budgets for the raw norms

Write $`A_\varphi=\zeta(2)\zeta(3)/\zeta(6)`$. Along any growing-degree sequence take $`T/D_d\to\infty`$ and $`(3A_\varphi/4)T\ge(1+\delta)c(P)`$ with fixed $`\delta>0`$. The median of $`\log R_q/\varphi(q)`$ over $`T/4\le\varphi(q)\le T`$ is $`(1+o(1))H`$. The window contains $`(3A_\varphi/4+o(1))T`$ orders. Apply (1) for each fixed relative tolerance. The lower exceptional set then occupies strictly less than half of the window. For nonreciprocal inputs the growth condition improves to $`T/(\sqrt d\,L)\to\infty`$. These smaller windows use the raw norms. The prime-removal estimate in the companion paper uses its native window.

For a bounded ceiling $`H\le B`$ and the compact envelope $`E_d=\prod_{\varphi(q)\le d}\Phi_q^{\lfloor d/\varphi(q)\rfloor}`$, one further obtains

```math
 \frac{\log|\mathop{\mathrm{Res}}(P,E_d)|}{d^2H}
 \ \ge\ \frac{\zeta(2)A_\varphi}{2}-\frac{c(P)}{2d}-o_B(1).
```

Indeed discard orders with $`\varphi(q)\le X=\lfloor\sqrt d\rfloor`$ and all compact marks at the full cutoff $`T=d`$. Their combined degree cost across all layers is at most $`O(dX)+dc(P)/2`$. Their resultants are nonzero integers. The remaining squarefree layers indexed by $`j\le d/X`$ have degrees $`O((d/j)^2)`$. Their square-root errors in (3) sum to $`O_B(d^{3/2}L^2)`$, and their radial errors sum to $`O_B(d^2 L/X)`$. Both are $`o_B(d^2H)`$ by Dobrowolski. The envelope degree is $`(\zeta(2)A_\varphi/2+o(1))d^2`$ and the matching upper bound follows from the one-sided subset bound. This gives convergence to the displayed constant when $`c(P)=o(d)`$. [Envelope layers and upper bound](the-median-cyclotomic-resultant-at-the-degree-of-the-input.md#all-compact-congruences-at-once).

## A nonreciprocal unit family at the square-root scale

Put $`Q_m=\prod_{q\le m}\Phi_q`$ and $`P_m=1+X^2(X-a)Q_m`$. Choose $`a\in\{1,2\}`$ so the coefficient immediately below the leading coefficient of $`P_m`$ is nonzero. The linear coefficient vanishes and both endpoints are one, so reversal does not preserve $`P_m`$ up to sign. At least one of its irreducible factors is nonreciprocal up to sign. Its roots are nontorsion algebraic units. For every $`q\le m`$ one has $`P_m\equiv1\bmod\Phi_q`$, so multiplicativity of the absolute integer resultants makes $`\Phi_q(\alpha)`$ a unit for every such factor and every one of its roots $`\alpha`$. The whole interval therefore also has $`\alpha^q-1`$ a unit. The factor degree $`d`$ tends to infinity by (1), and

```math
       d\le3+\sum_{q\le m}\varphi(q)
           =\left(\frac{3}{\pi^2}+o(1)\right)m^2 .
```

Consequently the $`\sqrt d`$ power in the nonreciprocal upper bound is optimal. The examples also have $`R_q=1`$ for every $`\varphi(q)\le T`$ whenever $`T\log\log(3T)=o(\sqrt d)`$, since then $`q\le m`$ by the classical lower bound for $`\varphi(q)/q`$. The construction imposes no height ceiling. Stewart attributes the general square-root lower bound for the initial run to Mossinghoff, Pinner and Vaaler following Boyd. This construction exhibits it in the nonreciprocal unit class. [Earlier initial-run bound and totient inequality](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf#page=2).

The [exact PARI/GP verifier](verify_radial_pairs_and_exceptional_orders.gp) checks simultaneous Vandermonde row division with a nonmonic polynomial and both unit conditions for 300 factor–order pairs in the construction.

## Every sufficiently large prime period when no conjugate is on the circle

Suppose $`c(P)=0`$. Uniformly at **every** positive integer $`j`$,

```math
   \left|\log|\mathop{\rm Res}(P,X^j-1)|-jH\right|
                   \ll d\big(\log(3d)+H\big).                          \tag{4}
```

For the reflected conjugate $`w=z/\max(1,|z|)^2`$, its contribution after subtraction is exactly $`\log|1-w^j|`$. This lies between $`\log(1-|w|)`$ and $`\log2`$. Equation (2) bounds the total loss uniformly in the time. Möbius inversion consequently gives

```math
         |\log R_q-\varphi(q)H|\ll 2^{\omega(q)}d\big(\log(3d)+H\big).
```

For any fixed relative tolerance $`\epsilon>0`$ and $`\eta>0`$, every exceptional order $`q`$ therefore satisfies

```math
       q\ll_{\epsilon,\eta}
          d^{\,1+(\log2+\eta)/\log\log(d+2)}.                           \tag{5}
```

Indeed $`q/\varphi(q)\ll\log\log(3q)`$, $`2^{\omega(q)}\le\exp((\log2+o(1))\log q/\log\log q)`$, and Dobrowolski bounds $`1+\log(3d)/H`$ by a fixed power of $`\log(3d)`$. For $`q\ge d`$ the resulting inequality first gives $`\log q\le(1+o(1))\log d`$; substituting once more gives (5). Stewart's general individual estimate has leading exponent three. The disjoint radial pairs give the improvement to one for this signature. [Stewart, Theorem 1.1 and its proof](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf#page=4).

For prime powers the same inversion uses only two terms, and $`\varphi(q)\ge q/2`$. Every prime power $`q\ge C_\epsilon d(1+\log(3d)/H)`$ therefore gives relative error at most $`\epsilon`$. For prime $`q`$ this conclusion still holds after deleting **all** factors of the rational prime $`q`$ from $`R_q`$, on enlarging $`C_\epsilon`$. Indeed for $`q>d+1`$ a native local root reducing to one satisfies $`v_q(z-1)\ge1/d>1/(q-1)`$, normalized by $`v_q(q)=1`$. The binomial formula then gives $`v_q(\Phi_q(z))=1`$. All other roots contribute zero. The total deletion costs at most $`d\log q`$. At $`q=C_\epsilon d(1+\log(3d)/H)`$, Dobrowolski gives $`\log q\ll\log(3d)+\log(2C_\epsilon)`$, and $`(\log q)/(q-1)`$ decreases thereafter. This proves the relative-error assertion for sufficiently large $`C_\epsilon`$, including at ramified places.

Thus when $`H/\log^{-2}(3d)\to\infty`$ and $`H`$ is bounded, every prime in $`[d\log^3(3d),2d\log^3(3d)]`$ recovers $`(1+o(1))H`$ from its exact-order norm for circle-free inputs. At the smallest heights allowed by Dobrowolski the sufficient window for this all-primes conclusion is larger. In either case the recovered exponent is proportional to the input height. This calculation yields no positive degree-independent lower bound for that height.
