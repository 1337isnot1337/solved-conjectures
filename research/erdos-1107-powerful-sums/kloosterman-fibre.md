# The prime transform and positive counts in almost all translated boxes

Keep $a=r+1$, $b=r$, $s=r+1$, $m=2s$, $d=2r$. Let $p\nmid 2ab$. For the torus fibre $F=\sum u_i^a v_i^b=n$ modulo $p$, write $K_p(n;\xi)$ for its unnormalized Fourier transform and subtract its independent unit-coordinate term:

```math
K'_p(n;\xi)=K_p(n;\xi)-p^{-1}
             \sum_{x\in(\mathbb F_p^\times)^m}e_p(\xi\cdot x).
```

For **every** frequency vector, including vectors with zero coordinates, and every $n\ne0\pmod p$, the centered transform satisfies

```math
|K'_p(n;\xi)|\ll_r p^{s-1/2}.
```

For $n=0$ the same estimate holds when all dual coordinates are nonzero and there is no choice of roots $z_i^d=W_i=H_i^a L_i^b$ over the algebraic closure with $\sum_{i=1}^s z_i=0$. Only the sum of the full list of roots enters this second condition. In particular, for squarefree $q$ with $(q,2ab\prod_i H_i L_i)=1$,

```math
|K_q(n;\xi)|\ll_{r,\epsilon}q^{s-1/2+\epsilon}
           \gcd(q,n,P_{[s]}(\mathbf W))^{1/2},
```

where $P_{[s]}$ is the full-set polynomial in the [squarefree calculation](squarefree-dual.md). At primes dividing all three quantities use the elementary $O_r(p^s)$ bound there, and multiply by the Chinese remainder theorem.

### An exact multiplicative Fourier calculation

For a finite field of size $k$ with nontrivial additive character $\psi$, put $B(t)=\sum_{u,v\ne0}\psi(u+v+t u^a v^b)$ for $t\ne0$. Its multiplicative transform with character $\chi$ equals $G(\chi)G(\bar\chi^a)G(\bar\chi^b)$, where $G(\chi)=\sum_{z\ne0}\chi(z)\psi(z)$. First take a field with $ab\mid k-1$. Let $T$ be the union of the character groups of orders dividing $a$ or $b$, including the trivial character once. It has $d$ elements. Define $C=\prod_{\rho\in T,\rho\ne1}G(\rho)$ and $c=-1/(a^a b^b)$. Then

```math
B(t)-1=\frac{k}{C}J(c/t),\qquad
J(z)=\sum_{\prod_{\rho\in T} x_\rho=z}
            \prod_{\rho\in T}\rho(x_\rho)\,\psi\left(\sum_{\rho\in T}x_\rho\right).
```

Indeed Hasse–Davenport multiplication at $a$ and $b$ rewrites the Mellin transform as $G(\chi)G(\bar\chi)\bar\chi(a^ab^b)\prod_{\rho\in T}G(\bar\chi\rho)/C$. For $\chi\ne1$ the first two factors multiply to $k\chi(-1)$. At the trivial character the original transform is $-1$ and the expression after replacing that product is $-k$. Subtracting the constant function one accounts for exactly this difference. Multiplicative inversion proves the identity. The [finite-field check](check_mellin.py) compares both sides at 124 nonzero parameters in four exact modular specializations of the roots of unity.

### The family over every good prime

Adding the two coordinate axes to the defining torus sum gives $B(t)-1$ as the complete affine-plane sum of $u+v+tu^a v^b$. It is the trace of a lisse sheaf $M$ pure of weight two on $\mathbb G_m$ over the original prime field. For Fu's Corollary 0.10 the monomials include both positive coordinate vectors and span the positive quadrant. The two outer edges of the Newton polygon have lattice distances $b/\gcd(b,a-1)=1$ and $a/\gcd(a,b-1)$ from the origin, prime to $p$. On each such edge the two monomial exponents have determinant $b$ or $a$ up to sign, so the polynomial is nondegenerate for every $t\ne0$. The normalized polygon area is $a+b$. Its two edges through zero have length one. The alternating face count gives rank $a+b-2+1=d$. [Lei Fu, Theorem 0.4(iii) and Corollary 0.10](https://arxiv.org/abs/1208.1373)

Over a finite extension containing all the required characters, the preceding trace identity identifies the semisimplification with the rank-$`d`$ twisted Kloosterman sheaf at $c/t$, up to a constant twist. To see that one twist works on every extension, use trace lifts of the additive character and norm lifts of the multiplicative characters. The trace convention for the Kloosterman sheaf contributes $(-1)^{d-1}$. Each of the $d-1$ Gauss sums in $C$ lifts to $(-1)^{e-1}G(\rho)^e$ in relative degree $e$. Thus the constant $(-1)^{d-1}k/C$ is raised to its $`e`$th power. Equality of all closed-point traces and Chebotarev give the identification. The Kloosterman sheaf is geometrically irreducible, so this describes the geometric local representation of $M$ itself.

In particular, $M(t/W_i)$ is tame at infinity. At zero its sole break is $1/d$. On wild inertia after the tame cover $t=z^{-d}$, its characters are the Artin–Schreier characters of $d\alpha z$ with $\alpha^d=cW_i$. One way to see the latter description is Katz's independence of the wild representation from the multiplicative characters. We can replace $T$ for this purpose by all characters of order dividing $d$ over a further finite extension. The Hasse–Davenport direct-image formula realizes that Kloosterman sheaf, up to a constant twist, as the direct image of the additive character of $d z$ under the $`d`$th power map. All these statements on geometric inertia persist over the original prime field. [Katz, Chapters 4, 5 §6 and Proposition 10.1](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf)

### Summing over the multiplier

Orthogonality expresses $p K'_p$ as a sum over $t\ne0$ of $\psi(-nt)$ times $s$ two-variable torus sums. When $H_i,L_i$ are units the corresponding factor is $`B(t/W_i)=1+\mathop{\mathrm{tr}}M(t/W_i)`$. Terms in which at least one such constant replaces a weight-two factor cost $O_r(p^{s-1})$ after division by $p$ if the other factors have size $O_r(p)$.

If just one dual coordinate vanishes, the pair sum is a bounded sum of multiplicative characters of $t$ with constant coefficients of absolute value at most $p$. For instance, for $H=0$ sum first over the $`a`$th powers of $u$, using the characters $\chi^a=1$. The coefficients are products of $G(\chi)$, $G(\bar\chi^b)$ and a root of unity from $L$. The case $L=0$ interchanges the variables. When both vanish the pair sum is $-(p-1)$ by uniformity on the units.

For $n\ne0$, the tensor product of any selected $M$ factors and Kummer characters is tame at infinity. After twisting by $\psi(-nt)$ it has no wild-inertia invariants there. For $n=0$ and all coordinates nonzero, take the product of all $s$ weight-two factors. Under the cover at zero its wild characters are indexed by sums $d\sum_i\alpha_i$. The stated full-set test makes every one nontrivial. In either case the relevant tensor has no geometrically constant quotient, hence vanishing compactly supported cohomology in degree two. Degree zero vanishes on the open curve as well. Its rank is bounded in terms of $r$, and the breaks are at most $1/d$ at zero and one at infinity. The Grothendieck–Ogg–Shafarevich formula bounds its first compactly supported Betti number in terms of $r$. With $j$ weight-two factors, Deligne's weight bound gives $O_r(p^{j+1/2})$ for its trace sum. The constant coefficients of the other factors cost at most $O_r(p^{s-j})$. Dividing by $p$ proves the estimates.

### The side length of the integer problem

Let $\mathcal B$ be a product of $m$ intervals of length $H\le p$ in the prime field. For a translate by $y$, let $C(y)$ count the unit points of $F=n$ in the translated box and let $U(y)$ count all unit tuples in it. For any $n\ne0\pmod p$, Parseval and the all-frequency bound give

```math
\frac1{p^m}\sum_y |C(y)-U(y)/p|^2
 =\frac1{p^{2m}}\sum_\xi |\widehat{1_{\mathcal B}}(\xi)|^2 |K'_p(n;\xi)|^2
 \ll_r H^m/p .
```

For $H\ge2$ one has $U(y)\ge(H-1)^m$. The proportion of translates with relative error greater than $\eta$ is therefore $O_r(p/(\eta^2 H^m))$. At $H\asymp p^{1/(2r+1)}$ the proportion with no solution is $O_r(p^{-1/(2r+1)})$. This is the factor length at which the integer values in the original positive box have size comparable to the modulus. The estimate averages over translations in the whole residue field. It leaves open whether the particular positive box needed for a given integer has a solution.

### Counting the full-set exception over the integers

Consider $1\le |H_i|,|L_i|\le Z$ with integer $Z$, and write $\delta=1/2-1/r$. If $s$ is even, the number of these vectors with $P_{[s]}=0$ is

```math
(s-1)!!\,(8E(Z))^{s/2}+O_{r,\epsilon}(Z^{s-1-\delta+\epsilon}),
```

where $E(Z)$ is the [exact positive pair-collision count](squarefree-dual.md). If $s$ is odd the count is between $c_r Z^{s-1}$ and $O_{r,\epsilon}(Z^{s-1+\epsilon})$.

Choose roots in a full vanishing sum and partition its indices into minimal vanishing subsums. A block of size two requires equal $W$ and has exactly $8E(Z)$ choices. In any larger block all radicals have the same Galois character over $\mathbb Q(\mu_d)$, as in the [squarefree argument](squarefree-dual.md). Thus the valuation lists of the $W$ modulo $d$ outside the primes dividing $d$ agree. For each list, the number of coordinate pairs realizing it is $O_r(Z^{1/r+1/2})$: the list fixes the $r$-free part of $H$ away from these primes, and given $H$ it fixes the square class of $L$ there. The possible prime exponents at the finitely many omitted primes can be reduced modulo $r$ and two respectively. The same argument in the squarefree calculation bounds the number of choices for two pairs with an equal list by $O_r(Z^2\log(2Z))$.

For a block of length $k\ge3$ use this pair bound, choose the next $k-3$ pairs with the same list, and reserve the last. The preceding $k-1$ pairs determine its $W$ up to boundedly many choices of roots, with $O_{r,\epsilon}(Z^\epsilon)$ factorizations each. The resulting exponent is at most $2+(k-3)(1/2+1/r)+\epsilon$, saving $1+(k-3)\delta$ from $k$ before the epsilon loss. There are boundedly many partitions. For even $s$ every partition involving a larger block saves at least $1+\delta$, by parity. The union of all perfect pairings gives the stated main term: two different pairings force a cycle of at least four equal $W$ values. Each additional pair of coordinates with a prescribed nonzero $W$ costs $O_{r,\epsilon}(Z^\epsilon)$, giving a total overlap $O_{r,\epsilon}(Z^{s-2+\epsilon})$. For odd $s$ there is a block of at least three, which saves at least one. The lower bound uses $(H,L),(H,4L),(H,9L)$ for the triple and independent equal pairs elsewhere. This quantifies the actual root condition on the leading tensor. Vanishing of this polynomial by itself gives no lower bound for the transform at a particular prime.
