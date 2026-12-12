# Counting the identities and controlling repeated denominators

We prove (4) and (7) of the [three-summand argument](proof.md). Use its parameters $`T=2^H`$, $`Q=2^K`$, its root convention from Section 4 and primes $`P\lt p\le T`$ for the six pair variables. The $m_i$ must be rough at **all** primes $p\le T$. Constants can depend on $P,\delta$ and on the fixed large integer $R$ in the range of $K$.

To count a denominator twice we keep $D,m_1,m_2,m_3$ fixed, allowing two assignments $a,a'$ of the pair variables and two exponents $K,K'$. Put

```math
 r_j=E_j/D_j,\qquad U_j=D r_j,\qquad
 E m_{\text{root}}=\sum_{j=1}^3 \sigma_j U_j m_j ,
 \tag{8}
```

where $`\sigma_j\in\{1,-1\}`$ are fixed by the root and (3). Use primes on the symbols for the second assignment. The $m_j$ in (8) are the three nonroot variables. Put

```math
 F_C(n)=\prod_{p\mid n}(1+C/p)
 \qquad(n\ne0).
```

The constant $C$ in such an upper bound can be increased a fixed number of times. For integers $`0\lt |n|\le T^{O(1)}`$, $`F_C(n)\le(\log H)^{O_C(1)}`$ by splitting at $H^2$ and using Mertens' prime sum.

## 1. Elementary sieving

Here are details of the uniform sieve estimates we need. In a box of three integer variables, impose integrality of one or both right sides of (8) divided by their corresponding $E$. The combined modulus divides $`EE'\le T^{24/5}`$, or $E$ for one equation. Use the exact local densities of these integrality conditions. Conditional on them, require the three variables and the one or two resulting quotients to be units at each prime at most $T$. For each prime let $g_p$ be the conditional probability of this event in uniform residues. The event is determined modulo $p$ except that we may use $p^2$ at a prime in the integrality modulus.

In these applications we count a proportion bounded above and below by positive absolute constant multiples of

```math
 (\text{density of integrality})\prod_{p\le T}g_p,
 \tag{9}
```

up to an additive $`O(T^{-20})`$, whenever the side lengths are at least $`T^{R-4}`$ and $R$ is sufficiently large. It suffices that $`1-g_p\le 5/p`$ for $p>10$. For an upper bound one may drop the unit tests at any primes. A local impossibility gives zero directly.

For completeness, impose the tests at primes up to 10 exactly. Group the other primes in
$`(T^{2^{-b-1}},T^{2^{-b}}]`$ for $`b=0,1,\ldots`$, omitting empty blocks. Each block has $`\sum (1-g_p)\le C_0`$ for an absolute constant by Mertens' estimate, and its product of $g_p$ is bounded below. Truncate inclusion-exclusion of failures at the even order $`k_b=2(B+b)`$ to give an upper polynomial # Counting the identities and controlling repeated denominators

We prove (4) and (7) of the [three-summand argument](proof.md). Use its parameters $`T=2^H`$, $`Q=2^K`$, its root convention from Section 4 and primes $`P\lt p\le T`$ for the six pair variables. The $m_i$ must be rough at **all** primes $p\le T$. Constants can depend on $P,\delta$ and on the fixed large integer $R$ in the range of $K$.

To count a denominator twice we keep $D,m_1,m_2,m_3$ fixed, allowing two assignments $a,a'$ of the pair variables and two exponents $K,K'$. Put

```math
 r_j=E_j/D_j,\qquad U_j=D r_j,\qquad
 E m_{\text{root}}=\sum_{j=1}^3 \sigma_j U_j m_j ,
 \tag{8}
```

where $`\sigma_j\in\{1,-1\}`$ are fixed by the root and (3). Use primes on the symbols for the second assignment. The $m_j$ in (8) are the three nonroot variables. Put

```math
 F_C(n)=\prod_{p\mid n}(1+C/p)
 \qquad(n\ne0).
```

The constant $C$ in such an upper bound can be increased a fixed number of times. For integers $`0\lt |n|\le T^{O(1)}`$, $`F_C(n)\le(\log H)^{O_C(1)}`$ by splitting at $H^2$ and using Mertens' prime sum.

## 1. Elementary sieving

Here are details of the uniform sieve estimates we need. In a box of three integer variables, impose integrality of one or both right sides of (8) divided by their corresponding $E$. The combined modulus divides $`EE'\le T^{24/5}`$, or $E$ for one equation. Use the exact local densities of these integrality conditions. Conditional on them, require the three variables and the one or two resulting quotients to be units at each prime at most $T$. For each prime let $g_p$ be the conditional probability of this event in uniform residues. The event is determined modulo $p$ except that we may use $p^2$ at a prime in the integrality modulus.

In these applications we count a proportion bounded above and below by positive absolute constant multiples of

```math
 (\text{density of integrality})\prod_{p\le T}g_p,
 \tag{9}
```

up to an additive $`O(T^{-20})`$, whenever the side lengths are at least $`T^{R-4}`$ and $R$ is sufficiently large. It suffices that $`1-g_p\le 5/p`$ for $p>10$. For an upper bound one may drop the unit tests at any primes. A local impossibility gives zero directly.

For completeness, impose the tests at primes up to 10 exactly. Group the other primes in
$`(T^{2^{-b-1}},T^{2^{-b}}]`$ for $`b=0,1,\ldots`$, omitting empty blocks. Each block has $`\sum (1-g_p)\le C_0`$ for an absolute constant by Mertens' estimate, and its product of $g_p$ is bounded below. Truncate inclusion-exclusion of failures at the even order $`k_b=2(B+b)`$ to give an upper polynomial U_b^*`$ in the indicators of failures. The preceding odd order gives a lower bound, with difference $X_b$ equal to the term of order $k_b$. Thus an upper bound for passing all blocks is $`\prod_b U_b^*`$. A lower bound is

```math
 \prod_b U_b^*-\sum_b X_b\prod_{a\ne b}U_a^* ,
```

by telescoping the products of nonnegative upper bounds and true indicators. Under independent local residues the expected $X_b$ is at most $`C_0^{k_b}/k_b!`$. The sum of these errors divided by their respective block success probabilities is as small as desired for a large fixed $B$. The expected bounds are therefore within constant factors of (9), restoring the integrality and small-prime conditions.

Each expanded term uses a squarefree product of tested primes at most $`T^{\sum_b k_b 2^{-b}}`$ times a fixed constant. There are at most $`T^{O_B(1)}`$ terms with multiplicity, since the product identifies the subset and there are $`O(\log H)`$ blocks. Including the integrality conditions, every period in every coordinate is at most $`T^{O_B(1)}`$. Counting complete residue boxes incurs a proportional-to-volume error at most $`T^{O_B(1)}/T^{R-4}`$ in the proportion, after summing all terms. Choose $R$ large enough for the asserted error. The Chinese remainder theorem gives exactly the independent local calculation on complete periods.

We also use the following consequence for primes in $`[X,2X)`$ with $`X\ge T^{3/5}/2`$, $`X\le T`$. For $`M\le T^{1/5}`$ and a unit residue class modulo $M$,

```math
 \sum_{\substack{X\le p\lt 2X\\p\equiv u\pmod M}}\frac1p
 \ll\frac1{\varphi(M)H}.
 \tag{10}
```

Indeed sieve the progression by primes up to $`T^\beta`$ for a sufficiently small fixed $\beta>0$. The same upper polynomials with $T^\beta$ in place of $T$ have period and total term count at most $`T^{O_B(\beta)}`$ in the progression index. Primes dividing $M$ impose no loss. The index interval has length at least $`T^{2/5}/2`$, so the rounding errors are negligible. Mertens' product gives a surviving proportion $`\ll M/(\varphi(M)H)`$. This proves (10).

## 2. One equation

For (4) use the original root 0 and the box in (3). All its sides exceed $`T^{R-4}`$ for large $H$. Each prime of $E$ divides just one of the three coefficients in (8), so the density of integrality is $1/E$. At a prime dividing $E$, conditional on integrality the two variables in the surviving binomial are units simultaneously with probability $1-1/p$. The third variable is free. Lifting by $p$ in a variable with unit coefficient makes the quotient uniform modulo $p$. Thus $`g_p=(1-1/p)^3`$. At a prime of $D$, exactly one coefficient is a unit and $`g_p=(1-1/p)^3`$ again. At all other primes the three coordinates and a linear form with three unit coefficients must be nonzero. They give four distinct hyperplanes, so

```math
 g_p=1-4/p+O(1/p^2).
```

This probability is positive even at the small primes. Modulo two three units sum to a unit, and for larger primes one can choose a nonzero last variable avoiding one value. The union bound gives $`1-g_p\le4/p`$ throughout. By Mertens' product, (9) is $`\gg 1/(EH^4)`$. Multiplying by the box volume proves (4).

For any root, enlarge the ranges of the three variables to $`Q/U_j\le m_j\le 4Q/U_j`$. The same argument for an upper bound gives

```math
 \sum_{m\in V(a,K)}\frac1{m_1m_2m_3}
 \ll\frac{F_C(DE)}{EH^4}.
 \tag{11}
```

Here and below we use the upper bound for the reciprocal weight on the enlarged box, which is within a constant factor of the reciprocal volume. The additive error in the sieve is harmless since $`E,E'\le T^{12/5}`$.

## 3. Two equations

If $`V(a,K)\cap V(a',K')`$ is nonempty, then

```math
 r'_j/r_j\asymp 2^{K'-K}\quad (1\le j\le3).
 \tag{12}
```

For fixed $a,a',K$ there are only boundedly many such $K'$. With $`(j,k,l)`$ cyclic on $`(1,2,3)`$ put

```math
 d_j=\gcd(E_j,E'_j),\quad d=d_1d_2d_3,\qquad
 \Delta_j=E_k D_l E'_l D'_k-E_l D_k E'_k D'_l .
```

For each $p\mid d_j$ the two congruences (8) reduce to binomials in $m_k,m_l$. Those variables are units, so the two coefficient ratios agree modulo $p$. After canceling the signs this gives

```math
 d_j\mid\Delta_j \quad(1\le j\le3).
 \tag{13}
```

A zero $\Delta_j$ forces $a=a'$. Indeed $`E_k D_l/(E_l D_k)`$ and its primed counterpart are reduced fractions. Equality, and separation of the part on primes of $D$, gives $`E_k=E'_k,E_l=E'_l,D_k=D'_k,D_l=D'_l`$. Then $D_j=D'_j$ too. By (13) at $k,l$, both $E_k$ and $E_l$ divide $E_j-E'_j$ since the other factors are units there. Their product is at least $`T^{6/5}`$, larger than either possible $E_j$, so these agree as well.

For distinct assignments with a nonempty intersection we have

```math
 \sum_{m\in V(a,K)\cap V(a',K')}\frac1{m_1m_2m_3}
 \ll\frac{d\,F_C(DEE')}{EE'H^5}
 \prod_{\substack{p\mid\Delta_1\\p\nmid DEE'}}(1+C/p).
 \tag{14}
```

Indeed, a prime in both moduli with different labels has two independent binomials, of rank two because the missing coordinates differ. With the same label the rank is one by (13). Thus the density of joint integrality is $`d/(EE')`$. Drop the unit conditions at primes dividing $DEE'$ after using their necessary consequences (13). Elsewhere we have five hyperplanes, the three coordinates and the two forms. They are distinct unless the forms are proportional, which implies $p\mid\Delta_1$. At good primes the local proportion is $`1-5/p+O(1/p^2)`$ by pairwise independence of the equations for distinct hyperplanes. Dropping conditions at exceptional primes costs the displayed factors relative to $`\prod_{p\le T}(1-1/p)^5`$. Apply Section 1 to the enlarged first box. This gives (14).

## 4. The diagonal and the remaining average

Square (6) of the [main proof](proof.md) and sum as in (7). For $a=a'$ there are $`O(H)`$ choices of the pair of exponents by (12). By (11) the contribution is bounded by

```math
 C H^3\sum_D\rho(D)\sum_a\pi_D(a)^2 E F_C(DE).
```

On the support, (5) and the count cutoff give

```math
 \pi_D(a)E\ll_P H^{-1-(19/10)\log 3} F_C(DE).
```

Since $`\sum_a\pi_D(a)\le1`$ and $`(19/10)\log 3>2`$, the diagonal is $o(1)$. The supply of different assignments of a given denominator matters here.

For $`a\ne a'`$, (14) and the same count of exponents leave $`O(H^2)`$ times the average of

```math
 d\,F_C(DEE')\prod_{\substack{p\mid\Delta_1\\p\nmid DEE'}}(1+C/p)
 \tag{15}
```

with weights $`\rho(D)\pi_D(a)\pi_D(a')`$ restricted to possible intersections. We show this average is $`O(H^{-2})`$.

Fix $D$ and both labelings $D_j,D'_j$ of its primes. They have combined probability $`3^{-2\omega(D)}`$ given $D$. We can afford any fixed factor $F_C(D)$, whose expectation under $\rho$ is bounded by $`\prod_p(1+C/p^2)`$. In the conditional sum over the $E$'s write

```math
 E_j=d_j u_j,\qquad E'_j=d_j v_j .
```

The weight including $d$ and $F_C(DEE')$ in (15) is at most a constant times

```math
 H^{-2}F_{C'}(D)
 \prod_{j=1}^3
 \frac{(1/9)^{\omega(d_j)} F_{C'}(d_j)}{d_j}
 \frac{(1/3)^{\omega(u_j)} F_{C'}(u_j)}{u_j}
 \frac{(1/3)^{\omega(v_j)} F_{C'}(v_j)}{v_j}.
 \tag{16}
```

All factors are squarefree with primes in $`(P,T]`$. This follows by applying (5) twice. The factors for the two assignments at a common prime may be bounded by $1+C'/p$ upon increasing $C'$. In independent upper sums each $u_j$ or $v_j$ costs $`O(H^{1/3})`$ and each $d_j$ costs $`O(H^{1/9})`$ by Euler products. Without further restrictions (16) thus sums to $`O(H^{1/3}F_{C'}(D))`$.

## 5. The two powers of $H$ in the average

First discard three negligible contributions. Throughout, $`0\lt|\Delta_j|\le 2T^4`$ and (13) holds. The last product in (15) is at most $`(\log H)^{O(1)}`$.

* If some $`p>H^{20}`$ divides $d_j$, single it out and fix all remaining factors. The integer $\Delta_j$ is independent of $d_j$, hence fixed. Its prime divisors above $H^{20}$ have total reciprocal sum $`O(H^{-19})`$, since it has $O(H)$ prime factors. In (16) these choices therefore cost $`O(H^{-19})`$ on top of the unrestricted estimate.
* If all primes of $d$ are at most $H^{20}$ but $`d>T^{1/10}`$, insert $`(d/T^{1/10})^{1/(20\log H)}`$. The three Euler products for $d_j$ then grow at most as a fixed power of $`\log H`$, since the prime weights are multiplied by at most $e$. The prefactor $`T^{-1/(200\log H)}`$ beats every power of $H$.
* Expand the last product in (15) as a sum of $`C^{\omega(c)}/c`$ over squarefree $`c\mid\Delta_1`$ with $`\gcd(c,DEE')=1`$. The part with $`c>T^{1/10}`$ costs at most $`T^{-1/10}(1+C)^{\omega(\Delta_1)}=T^{-1/10+o(1)}`$. Here $`\omega(n)!\le|n|`$ for nonzero $n$.

All three errors after averaging are $`o(H^{-2})`$, even allowing the factor $F_{C'}(D)$.

Now fix $d_j,c$ with $`M=dc\le T^{1/5}`$. Each $E_j$ has a unique prime $`q_j>T^{3/5}`$, necessarily in $u_j$. Hold all remaining factors, including $`u_j/q_j`$, fixed. We count the three primes $q_j$ with reciprocal weights. The bounded factors $`(1/3) F_{C'}(q_j)`$ are harmless.

* By (12) the three $`r'_j/r_j`$ are within constant factors of one another. Each is now a fixed positive number divided by $q_j$. Hence there are only $O(H)$ choices of three dyadic intervals for the $q_j$. After choosing one interval the other two have boundedly many possibilities.
* By (13) the ratio $`q_k/q_l`$ is prescribed modulo $d_j$ for cyclic $(j,k,l)$, and $`q_2/q_3`$ is prescribed modulo $c$. Indeed the two terms in $\Delta_j$ are fixed unit multiples of $q_k$ and $q_l$ modulo $d_j$, by coprimality within each assignment. The same holds for $\Delta_1$ modulo $c$. These four moduli are pairwise coprime. Thus at most $`\varphi(M)^2`$ triples of unit classes modulo $M$ are possible. The primes being counted exceed $M$.

For each dyadic triple apply (10) in all three variables. After summing over the intervals and classes the total prime weight is

```math
 \ll H\,\varphi(M)^2\left(\frac1{\varphi(M)H}\right)^3
 =\frac1{H^2\varphi(M)} .
```

Keep this bound while dropping the unused restrictions. The three $`u_j/q_j`$ and three $v_j$ cost $`O(H^2)`$ together, canceling the initial $`H^{-2}`$ in (16). The four sums over $d_j$ and $c$ now converge uniformly because the extra $`1/\varphi(M)`$ splits over these moduli. Each has local factors $`1+O(1/p^2)`$. Thus the required average of (15) is $`O(H^{-2})`$ after averaging also over $D$ and both labelings. This proves (7).
