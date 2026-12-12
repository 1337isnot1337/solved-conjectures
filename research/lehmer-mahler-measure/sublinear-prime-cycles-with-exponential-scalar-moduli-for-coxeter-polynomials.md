# Exponential scalar moduli on sublinear prime cycles for every Coxeter exponent

Let $`f=X^3-X-1`$, $`f^*=1-X^2-X^3`$ and $`\vartheta`$ be the positive root of $`f`$. For $`h\ge8`$, let $`H_h=X^{d_h/2}Q_h(X+X^{-1})`$ be the irreducible Salem factor of $`P_h=(X^hf-f^*)/(X-1)`$. Its other factors have orders in $`\{2,3,5,8,12,18,30\}`$, $`d_h=h+O(1)`$, and $`M(H_h)`$ tends to $`\vartheta`$ from below. For an odd prime $`p`$, write $`\Psi_p`$ for the minimal polynomial of $`\zeta_p+\zeta_p^{-1}`$. The largest scalar modulus and its normalized rate are
```math
 b_p(h)=\max_{u\in\mathbb Z}\gcd(Q_h(u),\Psi_p(u)),\qquad
 R_p(h)=\frac{2\log b_p(h)}{p-1}.
```
Both reflection sections admit $`b_p(h)`$ words from a single second-order recurrence at odd modulus prime to $`p`$. The maximizing moduli used below have these properties for all sufficiently large relevant primes. [Coxeter factors and their degrees, Theorem 1.1 and Corollary 1.3](https://www.math.fsu.edu/~hironaka/papers/en.pdf#page=2). [Coxeter measures and their limit](https://people.math.harvard.edu/~ctm/papers/home/text/papers/blowup/blowup.pdf#page=11). [Scalar recurrence and fixed-polynomial rate](one-modular-trace-captures-the-reflected-coloring-rate.md).

For **every** $`h\to\infty`$ one can choose a set of primes $`\mathcal P_h`$ with
```math
 |\mathcal P_h|\longrightarrow\infty,\qquad
 \min_{p\in\mathcal P_h}p\longrightarrow\infty,\qquad
 \max_{p\in\mathcal P_h}p=o(d_h),\qquad
 \max_{p\in\mathcal P_h}|R_p(h)-\log\vartheta|\longrightarrow0 .
```
There are also two specified growing primes $`p_+(h),p_0(h)\le h+4`$ for which
```math
 \liminf_{h\to\infty}R_{p_+(h)}(h)\ge\log(3/2)>\log\vartheta,\qquad
 b_{p_0(h)}(h)=1\quad\text{for all sufficiently large }h .
```
The primes in both assertions can be taken at least an absolute positive constant times $`(\log_2 h)^2/\log_3 h`$, where subscripts denote iterated logarithms. Thus a single growing prime can overestimate the actual Mahler rate for every exponent in this bounded-measure, irreducible family. Results that require a positive proportion of a prime window use a different hypothesis. [Short prime windows for the full primitive norm](the-first-exponential-prime-period-has-logarithmic-worst-case-size.md). [A criterion using many periods](how-short-a-cycle-must-be-to-exceed-the-mahler-rate.md).

The excess persists under pooling. For $`n>30`$ dividing $`h`$, the entire primitive trace ring is cyclic, with the same rational scalar trace $`-3/2`$ and normalized rate tending uniformly to $`\log 2`$. For $`n>30`$ dividing $`h-1`$, that ring is zero. One can force the excess at every period up to $`(1+o(1))\log d_h`$, or on all subproducts of a growing set of primes with pairwise coprime primitive moduli. [Full divisor-period computation](#the-full-primitive-ring-on-every-divisor-period).

## Equality of the trace ideals

Fix $`p>30`$, $`z=\zeta_p`$, $`t=z+z^{-1}`$, $`O=\mathbb Z[t]`$ and $`S=\mathbb Z[z]`$. For any integers $`h,a`$ congruent modulo $`p`$ one has
```math
 \frac{z^hf(z)-f^*(z)}{z-1}
       =\frac{z^af(z)-f^*(z)}{z-1}.
```
For $`h\ge8`$ the left side generates $`Q_h(t)S`$. Indeed $`z`$ and all the values of the cyclotomic factors removed from $`P_h`$ are units. For the latter claim, $`\Phi_j(z)`$ is a unit for each of the seven listed orders by the cyclotomic resultant formula, since $`j>1`$ and $`p>30`$ is prime. The identity $`S=O\oplus Oz`$ follows from $`z^2=tz-1`$ and the nonreal embedding of $`z`$ above the real field $`\mathbb Q(t)`$. Thus $`I S\cap O=I`$ for every ideal $`I`$ of $`O`$. In particular $`Q_h(t)O=Q_a(t)O`$ when $`a\ge8`$. [Cyclotomic resultant formula](https://doi.org/10.5486/pmd.1997.1721).

For every rational integer $`c>0`$ and residue $`u\bmod c`$ with $`\Psi_p(u)=0\bmod c`$, evaluation $`t\mapsto u`$ defines a ring map $`O\to\mathbb Z/c\mathbb Z`$. It factors through the quotient by $`Q_h(t)`$ precisely when $`Q_h(u)=0\bmod c`$. Equality of the two ideals proves equality of all these congruence tests, in particular
```math
                    b_p(h)=b_p(a)\quad (h,a\ge8,\ p\mid h-a).
```
This includes primes dividing the discriminant and the ramified residue characteristic $`p`$. For the fixed polynomials used below, the ramified characteristic makes no contribution for large $`p`$ because it would divide their nonzero value at $`t=2`$. Also $`2`$ does not support a linear primitive trace for $`p>3`$.

## Many sublinear primes for every exponent

Fix an integer $`K\ge2`$. For each residue class modulo $`K`$, choose $`2K`$ consecutive terms of that arithmetic progression, all at least eight and sufficiently large that each chosen $`a`$ has $`|\log M(H_a)-\log\vartheta|<1/K`$. Pair consecutive terms disjointly, so each pair takes the form $`a,a+K`$. Make these finitely many choices before varying $`h`$. For each pair in the class of $`h`$, the integers $`v=(h-a)/K`$ and $`v-1`$ are consecutive and positive for large $`h`$.

Write $`P^+(s)`$ for the largest prime factor of $`s>1`$. Pastén's Corollary 1.5 gives
```math
 P^+(xy(x+y))\gg\frac{(\log_2 y)^2}{\log_3 y}
```
for coprime positive $`x<y`$ tending through large $`y`$. With $`x=1,y=v-1`$ choose $`p=P^+(v(v-1))`$. It satisfies $`p\le h/K`$, divides $`h-a`$ or $`h-a-K`$, and tends to infinity. For all sufficiently large $`h`$ depending on $`K`$, one has $`v-1\ge\sqrt h`$. Hence the displayed lower bound holds with $`h`$ in place of $`y`$ and an absolute implied constant. The weaker conclusion $`p\to\infty`$ also follows from finiteness of pairs of consecutive integers supported on a fixed finite set of primes. [Pastén, Corollary 1.5](https://arxiv.org/pdf/2312.03566#page=3).

For the selected shift $`a'`$ in the pair, ideal equality gives $`R_p(h)=R_p(a')`$. At this fixed irreducible reciprocal polynomial $`R_p(a')\to\log M(H_{a'})`$ through all primes. There are finitely many shifts for fixed $`K`$, so the error is eventually below $`1/K`$ for all of them. Two different pairs give different primes once the lower bound exceeds every difference of two selected shifts, since a common prime would divide that nonzero difference. This proves that for every fixed $`K`$, all sufficiently large $`h`$ give $`K`$ such primes with $`|R_p(h)-\log\vartheta|<2/K`$. Let $`K`$ increase in successive sufficiently late ranges to obtain the first assertion. This diagonal choice gives a sublinear upper bound without an asserted fixed power saving. [Fixed-polynomial scalar theorem](one-modular-trace-captures-the-reflected-coloring-rate.md).

The same proof works for a fixed Laurent polynomial $`A(X,Y)`$ when $`A(X,X^h)`$, up to a Laurent monomial and a fixed polynomial independent of $`h`$, is a reciprocal irreducible $`G_h`$ times cyclotomic factors of orders in a fixed finite set excluding one. Assume the fixed polynomial is nonzero, and $`\log M(G_h)\to m_*>0`$. At all sufficiently large prime periods its value at $`z`$ is nonzero. Congruence of exponents gives equality in the cyclotomic field, so this common value cancels. The remaining factors outside $`G_h`$ are units, and the argument gives the same many-prime convergence to $`m_*`$.

## Two opposing rates for every exponent

For the four fixed exponents $`a=0,-4,1,2`$, clear negative powers in $`(X^a f-f^*)/(X-1)`$ by multiplying by $`X^{\max(0,-a)}`$. The polynomials obtained are, respectively,
```math
 2X^2+3X+2,\quad X^6+2X^5+2X^4+X^3+2X^2+2X+1,\quad
 (X+1)(X^2+X+1),\quad \Phi_5(X).
```
Thus at primes dividing $`h-1`$ or $`h-2`$, the trace ideal is the unit ideal. At $`p\mid h`$, it is generated by $`2t+3`$. If $`e=(p-1)/2`$ its absolute norm is the odd integer $`B=|2^e\Psi_p(-3/2)|`$. Every scalar modulus divides $`B`$ by the resultant identity, and $`u=-3/2\bmod B`$ attains it because $`2`$ is invertible. Consequently $`b_p(h)=B`$. The two roots of $`2X^2+3X+2`$ have absolute value one and are nontorsion, since their trace $`-3/2`$ is not an algebraic integer. The cyclotomic resultant equals $`B^2`$. The identity $`\Phi_p(X)=(X^p-1)/(X-1)`$ and Gel'fond's estimate $`\log|\alpha^p-1|=o(p)`$ for each root give
```math
                 R_p(h)\longrightarrow\log 2\quad(p\mid h,\ p\to\infty).
```
[Gel'fond estimate and cyclic resultants, Lemma 1.10](https://durham-repository.worktribe.com/OutputFile/1124607#page=10).

For $`a=-4`$, the sextic has trace polynomial $`q(T)=T^3+2T^2-T-3`$. It is irreducible as a cubic by the rational-root test, and has discriminant $`-31`$. Its unique real root $`r`$ is strictly between $`1`$ and $`23/20`$, by evaluation at these endpoints. Since $`r^2-4`$ is negative at this real embedding, it is a nonsquare in $`\mathbb Q(r)`$. The sextic is therefore irreducible. Write its two nonreal traces as $`u\pm iv`$. Vieta gives
```math
 u=-(r+2)/2,\qquad v^2=3/r-(r+2)^2/4>1/8,\qquad u^2>9/4 .
```
There is one exterior root above each nonreal trace, of equal modulus $`\sqrt{M}`$, where $`M`$ is the Mahler measure of the sextic. The equation for their trace ellipse is
```math
             \frac{u^2}{M+M^{-1}+2}+\frac{v^2}{M+M^{-1}-2}=1 .
```
At $`1<M\le3/2`$ the left side would exceed $`(9/4)/(25/6)+(1/8)/(1/6)>1`$. Hence $`M>3/2`$. At $`p\mid h+4`$ ideal equality and the fixed sextic scalar theorem give $`R_p(h)\to\log M`$ as $`p\to\infty`$.

Now put $`p_+(h)=P^+(h(h+4))`$ and $`p_0(h)=P^+((h-1)(h-2))`$. For the first prime apply Pastén to $`x=4/\gcd(4,h)`$ and $`y=h/\gcd(4,h)`$. For the second apply it to $`x=1,y=h-2`$. In each case the prime grows at the stated iterated logarithm rate. Eventually these primes are distinct, since an overlap would divide a nonzero difference between the shifts $`0,-4`$ and $`1,2`$. The two limits already proved give the asserted excess and vanishing.

## The full primitive ring on every divisor period

For every $`n>30`$, equality of trace ideals still holds whenever $`h,a\ge8`$ are congruent modulo $`n`$. At a primitive $`n`$th root, a removed factor $`\Phi_j`$ can be a nonunit only if $`j\mid n`$, since $`j\le30<n`$. For such orders the two polynomials already agree at a primitive $`j`$th root, so the factor occurs in both or neither. All the removed cyclotomic factors are simple. The quotient of their values is a unit, giving the same extension-and-contraction proof as for prime periods. The identical reasoning applies to the four displayed shifts, whose cyclotomic factors are simple or absent. Thus the full primitive ring is zero at **every** $`n>30`$ dividing $`h-1`$ or $`h-2`$.

For any $`n>2`$ write $`\Psi_n`$ for the minimal polynomial of $`z+z^{-1}`$ at a primitive $`n`$th root $`z`$. Put $`t=z+z^{-1}`$ and $`O_n=\mathbb Z[t]`$, and define $`b_n(h)`$ by the same scalar gcd formula. At **every** divisor $`n>30`$ of $`h`$, the entire primitive trace ring is a scalar ring:
```math
  O_n/(Q_h(t))\simeq\mathbb Z/b_n(h)\mathbb Z,\qquad
  2t=-3\pmod{Q_h(t)},\qquad
  b_n(h)=|2^{\varphi(n)/2}\Psi_n(-3/2)|=|\mathop{\mathrm{Res}}(H_h,\Phi_n)|^{1/2}.
```
These moduli are odd. In particular a single integer congruent to $`-3/2`$ modulo their least common multiple gives every maximum simultaneously. Uniformly over such pairs $`(h,n)`$,
```math
 \frac{2\log b_n(h)}{\varphi(n)}=\log 2+
 O\!\left(\frac{(1+2^{\omega(n)})\log(2n)}{\varphi(n)}\right)
 =\log 2+o(1)\qquad(n\longrightarrow\infty).
```
Here $`\omega(n)`$ counts distinct prime divisors.

Indeed $`P_h(z)=P_0(z)=z(2t+3)`$. None of the removed orders divides $`n`$ in this case, since $`P_0`$ has no cyclotomic root. Thus all removed factors evaluate to units, and the free extension and contraction gives $`(2t+3)=(Q_h(t))`$ in $`O_n`$. Put $`e=\varphi(n)/2`$ and $`B=|2^e\Psi_n(-3/2)|`$. The quotient by $`2t+3`$ has order $`B`$ by the norm and determinant formula. This order is odd by monicity. Evaluation at $`-3/2\bmod B`$ surjects onto $`\mathbb Z/B\mathbb Z`$, giving an isomorphism by equality of orders. This is the maximum scalar modulus, since every scalar solution defines a surjection from the primitive trace ring. The norm from the full cyclotomic ring counts every real embedding twice, proving the square identity.

For a root $`\alpha`$ of $`2X^2+3X+2`$, the standard lower bound from a linear form in the logarithms of $`\alpha`$ and $`-1`$ gives $`|\log|\alpha^j-1||=O(\log(2j))`$. The upper bound on $`|\alpha^j-1|`$ is two, and the constant in the lower bound is fixed by this quadratic. Möbius inversion over divisors then gives $`|\log|\Phi_n(\alpha)||=O(2^{\omega(n)}\log(2n))`$. The leading coefficient two in $`P_0`$ contributes $`\varphi(n)\log 2`$ to the full log resultant. The displayed uniform error follows. It tends to zero since $`2^{\omega(n)}=n^{o(1)}`$ and $`\varphi(n)=n^{1-o(1)}`$. [Linear forms and cyclotomic resultants](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf). [Cyclotomic resultant formula](https://doi.org/10.5486/pmd.1997.1721).

Taking $`h=\mathop{\mathrm{lcm}}(1,\ldots,Y)`$ forces exact scalar recovery and the excess rate on every growing period through $`Y\sim\log d_h`$, by the prime number theorem. Taking $`h`$ instead to be the product of the primes in $`[X,2X]`$ forces the same conclusion for **all nonempty subproducts**, through $`n=h`$ itself. For the individual prime moduli there is also coprimality. If an odd prime divided $`b_p(h)`$ and $`b_\ell(h)`$ for distinct primes $`p,\ell>30`$, then the same trace $`-3/2`$ would be a common root of $`\Psi_p,\Psi_\ell`$ in that characteristic. A lift to a solution of $`z+z^{-1}=-3/2`$ in the algebraic closure would give a common root of $`\Phi_p,\Phi_\ell`$, which have resultant one. Thus coprime scalar moduli, one common trace, and recovery of the full norm on every subproduct can all occur together with a limiting rate strictly above the Mahler rate of the moving irreducible factor.

One can require pairwise coprimality across **the entire divisor lattice**. Let $`h`$ be the product of the primes in $`[X,3X/2]`$, with $`X>30`$. Suppose $`q\mid h`$ divides $`b_n(h)`$ for $`1<n\mid h`$. In characteristic $`q`$, a root of $`Z^2+(3/2)Z+1`$ must then have multiplicative order $`m=n/q^{v_q(n)}`$, by reduction of the cyclotomic polynomial. Its order divides $`q-1`$ or $`q+1`$, since the two roots are reciprocal and Frobenius permutes them. If $`m=1`$ the trace is two and $`q\mid7`$. If $`m>1`$ any prime divisor of $`m`$ is odd and at least $`X`$, while the even integers $`q\pm1`$ are smaller than $`2X`$. Both cases are impossible. Hence every $`b_n(h)`$ is coprime to $`h`$. At any prime outside $`h`$, the two reciprocal roots with trace $`-3/2`$ have one well-defined order, so that prime divides at most one $`b_n(h)`$ with $`n\mid h`$. All the nontrivial divisor moduli are therefore pairwise coprime.

There is an exact computation before separating any divisor periods. For $`N>1`$ coprime to $`30`$ put $`F_N=(X^N-1)/(X-1)`$. If $`N\mid h`$ then
```math
  \mathbb Z[X]/(F_N,H_h)\simeq(\mathbb Z/|U_N|\mathbb Z)^2
  \quad\text{as additive groups},\qquad
  U_0=0,\quad U_1=1,\quad U_{k+2}=U_{k+1}-2U_k .
```
If $`N\mid h-1`$, this group is zero. In fact all removed cyclotomics are units modulo $`F_N`$, as their orders are greater than one and supported on $`2,3,5`$, whereas all nontrivial divisors of $`N`$ are coprime to $`30`$. On the first branch $`P_h\equiv P_0\bmod F_N`$ by the geometric series; on the second $`P_h\equiv P_1\bmod F_N`$, where $`P_1`$ is a unit. For the first branch put $`e=(N-1)/2`$ and $`W_N=\prod_{1<n\mid N}\Psi_n`$. Then $`F_N=X^eW_N(X+X^{-1})`$. Over $`\mathbb Z[T]/(W_N)`$, adjoining a root of $`X^2-TX+1`$ gives a free module of rank two and the ring $`\mathbb Z[X]/F_N`$, by eliminating $`T=X+X^{-1}`$. Imposing $`P_0=0`$ imposes $`2T+3=0`$, so the scalar quotient has odd order $`|2^e W_N(-3/2)|`$ and is cyclic by the preceding evaluation proof. Its order squared is $`|\mathop{\mathrm{Res}}(P_0,F_N)|`$. Write $`\omega=(1+\sqrt{-7})/2`$ and $`\alpha=\omega/\bar\omega`$, a root of $`P_0`$. Since $`|\omega|^2=2`$, the resultant equals
```math
 2^{N-1}\left|\frac{\alpha^N-1}{\alpha-1}\right|^2
   =\left|\frac{\omega^N-\bar\omega^N}{\omega-\bar\omega}\right|^2=U_N^2 .
```
In particular the log order of this full augmented group is $`(N-1)\log 2+O(\log(2N))`$. For the other sign of the Salem–Boyd construction a related calculation produces two cyclic factors at the double-exponent period. [Fixed-point group for the other sign](short-period-groups-of-salem-automorphisms.md#a-family-with-two-cyclic-factors).

## Prescribing the outcomes across a whole prime window

Assign each prime $`p\in[X,2X]`$ any shift from the fixed list $`0,1,8,-4`$. The Chinese remainder theorem supplies $`h`$ in $`[L,2L)`$, where $`L`$ is the product of those primes, with $`h`$ congruent to the designated shift at each prime. Thus $`\log d_h\sim X`$. Each scalar modulus is exactly that of its designated specialization, uniformly over all assignments. The four rates approach, respectively, $`\log 2`$, zero, the logarithm of Lehmer's number, and the logarithm of the sextic measure above. In particular any prescribed fraction of this whole prime window can exhibit the excess $`\log 2-\log\vartheta`$, while the remaining prime moduli are one. If only two distinct primes $`p,\ell\in[X,2X]`$ are prescribed, taking $`p\ell\le h<2p\ell`$ gives the opposing outcomes on the same square-root degree scale. The two prescribed primes account for a vanishing fraction of that window. Moreover, for any assignment of the two shifts zero and one, their respective prime products divide $`h`$ and $`h-1`$. The maximal and vanishing full primitive rings persist on all nonempty subproducts within each group.

## Arbitrarily slow cutoffs in natural density

Let $`Y(h)\to\infty`$ at any prescribed speed. For every fixed tolerance $`\epsilon>0`$ and positive integers $`J,A`$, a set of exponents of natural density one has at least $`J`$ primes $`A<p\le Y(h)`$ with $`|R_p(h)-\log 2|<\epsilon`$, and at least $`J`$ others in the same range with $`b_p(h)=1`$.

Indeed, for fixed $`B>A`$ the number of primes in $`(A,B]`$ dividing $`h`$ has mean $`\mu=\sum_{A<p\le B}1/p`$ and variance at most $`\mu`$ under natural density, by the Chinese remainder theorem. The same holds for divisors of $`h-1`$. Enlarge $`A`$ to ensure the required tolerance in the zero-exponent specialization and to exclude the seven cyclotomic orders. As $`B`$ increases the mean diverges. Chebyshev's inequality bounds the upper density of having fewer than $`J`$ qualifying primes of either kind by $`2\mu/(\mu-J)^2`$ once $`\mu>J`$, since eventually $`Y(h)\ge B`$. Letting $`B\to\infty`$ proves the claim. Thus an arbitrarily slowly increasing search cutoff can exhibit both rates on the same inputs in density, even though the fixed-input large-prime limit always equals the true rate.

The [exact verifier](verify_coxeter_prime_aliases.gp) checks the four shifts, the full trace-ideal identity after removing the moving cyclotomic factors, the exact linear-ideal denominator, the rational sextic inequalities, the full primitive rings on composite divisor periods, and the Smith invariants of the combined augmented group.
