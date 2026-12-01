# Character cancellation in the witness-product count

**Status:** Unconditional first-occurrence bound for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The conjecture on the largest gaps remains open.

Let $M_{\min}(H)$ be the least product of distinct prime squares for which a choice of one residue class per square covers $[1,H]$. There is an absolute constant $c>0$ such that, for all sufficiently large $H$, some positive start of an $H$-term nonsquarefree run satisfies

```math
n\le M_{\min}(H)\exp\!\left(-c\frac{H^{9/16}}{(\log H)^{13/16}}\right).
```

For one set of witnesses there are at least $m!\exp(-C H^{9/16}/(\log H)^{13/16})$ distinct starts below this bound, where $m$ is the number of positions left by the small primes of a minimum-modulus cover. The previous bound saved a term of order $\sqrt H/\log H$ in the logarithm. [Earlier argument](witness-product-mixing.md)

## The witness distribution

Keep the small-prime phases of a minimum-modulus cover. They leave $H/2\le m\le H$ offsets and its large witnesses are the first $m$ primes $p_1,\ldots,p_m$ above $\sqrt H$. Let $\mathcal P$ be the set of primes in $[p_m,2p_m]$, with size $P\asymp H$ and upper endpoint $B=2p_m\asymp H\log H$. [Minimum-modulus construction](witness-product-mixing.md#fixed-and-varying-witnesses)

Put $L=\log H$, $k=\lfloor b H^{9/16}/L^{13/16}\rfloor$, and $s=4k$, with $b>0$ a sufficiently small absolute constant. Hold the first $m-s$ witnesses fixed, and replace the last $s$ by a uniformly chosen $s$-element subset $S$ of $\mathcal P$. Write $U=\prod_{r\in S}r$, $M_0$ for the product of the fixed squares (including the selected small squares), and $M=M_0U^2$. The prime number theorem gives $p_{m-s+1}/p_m\to1$, so

```math
M\le 4^{2s} M_{\min}(H).
```

For a fixed large witness $p_i$ with $q_i=p_i^2$, its phase at frequency $h$ is the residue $c_i U^{-2}\bmod q_i$ divided by $q_i$, where $c_i=h(M_0/q_i)^{-1}\bmod q_i$. Use the same $H$ bins of length $1/H$ as in the weighted permanent estimate.

## A single bin in multiplicative characters

Fix a small constant $\rho>0$ and consider a fixed row with $p_i\ge\rho H\log H$ and $p_i\nmid h$, so $c_i$ is a unit. For any prescribed bin let

```math
f_i(u)={\bf 1}_{\{c_i u^{-2}\bmod q_i\ \in J_i\}},
\qquad u\in G_i=(\mathbb Z/q_i\mathbb Z)^\times,
```

where $J_i$ is the interval of integer residues of that bin. Its size is at most $q_i/H+1$. Write $\widehat f_i(\chi)=|G_i|^{-1}\sum_{u\in G_i}f_i(u)\overline{\chi(u)}$. The principal coefficient is at most $C/H$, since a unit square has at most two roots. For every nonprincipal character,

```math
|\widehat f_i(\chi)|\ll_\rho H^{-9/8}L^{-3/8}.
```

Indeed, odd characters give zero by the symmetry $u\mapsto -u$. For an even character choose a character $\psi$ with $\psi^{-2}=\chi$, using that $G_i$ is cyclic. Denote its quadratic character by $\lambda_i$. Substitute $y=c_i u^{-2}$ and use the indicator $(1+\lambda_i(y c_i^{-1}))/2$ for the coset $c_i G_i^2$. Then $|G_i|\widehat f_i(\chi)$ is the sum of two character sums over $J_i$, each multiplied by a complex number of absolute value one. Their characters are $\overline\psi$ and $\overline\psi\lambda_i$, both nonprincipal when $\chi$ is nonprincipal. Extend them by zero off the units.

For primitive characters modulo $q_i=p_i^2$, the logarithmic form of Burgess's estimate with $r=2$ bounds the sum by $O(|J_i|^{1/2}q_i^{3/16}(\log q_i)^{1/4})$. The additional divisor and totient factors in Theorem 1.2 are bounded for prime squares. Using $|J_i|^{1/2}\ll p_i/\sqrt H$ and dividing by $\varphi(q_i)$ gives $O(H^{-1/2}p_i^{-5/8}(\log p_i)^{1/4})$, which is the stated bound since $p_i\asymp_\rho H\log H$. For an imprimitive nonprincipal character, complete periods modulo $p_i$ contribute zero. The same estimate with modulus $p_i$ on the remaining interval of length at most $p_i$ gives a smaller bound. [Hasanalizade et al., Theorem 1.2](https://arxiv.org/pdf/2511.17778#page=2)

## Character moments for products of distinct primes

For a character $\chi$ of a product of selected fixed squares write $z(\chi)=P^{-1}\sum_{r\in\mathcal P}\chi(r)$. There is an absolute $C_0$ such that

```math
\left|\mathbb E_S\chi(U)\right|
\le C_0^s\left(|z(\chi)|^s+(s/P)^{s/2}\right).
```

The expectation is the degree-$`s`$ elementary symmetric polynomial in $\chi(r)$, divided by $\binom Ps$. Put $d=\max(|z(\chi)|,\sqrt{s/P})$ and $R_0=s/(P d)=o(1)$. On the circle $|u|=R_0$, the product $\prod_{r\in\mathcal P}(1+u\chi(r))$ has absolute value at most $\exp(P R_0 |z(\chi)|+O(P R_0^2))=\exp(O(s))$, using $`\log|1+w|\le\mathop{\mathrm{Re}}w+O(|w|^2)`$. Cauchy's coefficient formula bounds the numerator by $R_0^{-s}\exp(O(s))$. The denominator is at least $P^s\exp(-O(s^2/P))/s!$. Since $s!\le s^s$ and $s=o(P)$, the ratio is at most $C_0^s d^s$.

Fix a set $I'$ of $t\ge1$ rows and put $R_{I'}=\prod_{i\in I'}q_i$. Character orthogonality expresses $\sum_{\chi\bmod R_{I'}}|z(\chi)|^{4t}$ as $\varphi(R_{I'})/P^{4t}$ times the number of pairs of ordered $2t$-tuples from $\mathcal P$ whose products are congruent. Here repetitions in the tuples are allowed. Given the first tuple, the second product lies in a specified class and is at most $B^{2t}$. It has at most $1+B^{2t}/R_{I'}$ values, with at most $(2t)!$ tuples per value by unique factorization. As $R_{I'}\le B^{2t}$,

```math
\sum_{\chi\bmod R_{I'}}|z(\chi)|^{4t}
\le 2(2t)!\,(B/P)^{2t}
\le 2(C k L)^{2t}\qquad (1\le t\le k).
```

For characters on a larger row set whose nonprincipal components are exactly on $I'$, the same moment bound holds. Since $s=4k\ge4t$ and $|z(\chi)|\le1$, it also bounds the sum of $|z(\chi)|^s$ on that support.

## Simultaneous constraints

Fix $h$ and $k$ eligible rows $I$, with one prescribed bin per row. Let $F=\prod_{i\in I}f_i$ on $G=\prod_{i\in I}G_i$. Expand $\mathbb E_S F(U)$ on the characters of $G$, using CRT to identify $U$ with its tuple of residues. The contribution from the $|z(\chi)|^s$ term is bounded by grouping the characters by the set of their nonprincipal components. For a support of size $t$, their coefficient is at most $(C/H)^k H^{-t/8}L^{-3t/8}$ by the bin bounds. Apply the moment estimate on each support, and allow the term $t=0$ for the principal character. Including the factor $C_0^s$, the resulting bound is

```math
2C_0^{4k}(C/H)^k
\left(1+C k^2H^{-1/8}L^{13/8}\right)^k
\le \left(C_1(H^{-1}+k^2H^{-9/8}L^{13/8})\right)^k .
```

For the term $(s/P)^{s/2}$ use Cauchy–Schwarz and Parseval on $G$. Since $F$ is an indicator with mean at most $(C/H)^k$ and $|G|\le B^{2k}$, one has $\sum_\chi|\widehat F(\chi)|\le(C B/\sqrt H)^k$. The contribution of this second term, including $C_0^s$, is at most $(C_2 k^2 L H^{-3/2})^k$. In total the probability of the prescribed bins is at most

```math
\left(C_1(H^{-1}+k^2H^{-9/8}L^{13/8})\right)^k
+\left(C_2 k^2 L H^{-3/2}\right)^k .
```

Both estimates are uniform in $h$ and in the choice of bins and eligible rows. The first base is at most $C_1(b^2+H^{-1})$ and the second tends to zero. The factor $L^{13/8}$ in the first base comes from the $(B/P)^2$ cost and the $L^{-3/8}$ factor in the bin coefficient.

## Discrepancy and first occurrence

Take $K=\lfloor e^{20k}\rfloor$ and fix $\tau>0$ so small that $2e\sqrt{(1+4\pi)\tau}\le1/2$. Choose $\rho=\tau/16$ in the row cutoff. For each $1\le h\le K$ the number of ineligible rows is less than $\tau H/2$ for large $H$. The fixed primes below $\rho H\log H$ account for at most $2\rho H$ by the prime number theorem. The $s$ varying rows and the at most $2\log K/\log H$ fixed prime divisors of $h$ together account for $o(H)$ more rows.

If a bin contains at least $\tau H$ phases, then it contains at least $\tau H/2$ eligible rows and supplies at least $\binom{\lfloor\tau H/2\rfloor}{k}$ qualifying $k$-subsets. Sum expectations over bins and row subsets and divide by this lower bound. The ratio of binomial coefficients is at most $(4/\tau)^k$. Choose $b$ so small that $4 C_1 b^2/\tau<e^{-24}$. For large $H$ the probability of any heavy bin at a given frequency is at most $2H e^{-23k}$. The union over $h\le K$ has probability at most $2H e^{-3k}=o(1)$. [Heavy-bin counting argument](witness-product-mixing.md#uniform-control-up-to-exponential-frequencies)

Choose a set of witnesses with no such heavy bins, and let $\mu$ be the distribution of its CRT representatives divided by $M$, over all assignments to the surviving offsets. The weighted permanent bound with the maximum bin occupancy at most $\tau H$ gives $|\widehat\mu(h)|\le2^{-m}$ for $1\le h\le K$. The Erdős–Turán inequality gives discrepancy $O(K^{-1})$ because $\log K=o(H)$. An origin arc of length $C/K$ contains $\gg m!/K$ distinct representatives, all positive by their prescribed residues at the large squares. Their actual starts satisfy

```math
n\ll M/K\le M_{\min}(H)\exp\bigl(-(20-8\log4)k+O(1)\bigr).
```

The coefficient $20-8\log4$ is positive, so the two asserted bounds follow. The saving in $\log n$ is still smaller than the order $H\log H$ needed to reach the first-moment scale. [Weighted permanent estimate](crt-phase-crowding.md#actual-coefficients-and-occupancy) · [Erdős–Turán inequality](https://public.websites.umich.edu/hlm/math775/ch16.pdf#page=6) · [Jiang, Section 5](https://arxiv.org/html/2609.09221v4#S5)

Run [the arithmetic diagnostic](check_witness_product_characters.py) for finite character-coefficient identities, the product collision count, and the distinct-subset moment bound in signed examples.
