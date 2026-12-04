# The first exponential prime period has logarithmic worst-case size in the Coxeter family

Fix a nonconstant monic $`F\in\mathbb Z[X]`$ of nonzero constant term, with no unit-circle roots and $`\gcd(F,F^*)=1`$, where $`F^*=X^{\deg F}F(1/X)`$. Fix one sign and remove the cyclotomic factors of $`X^h F\pm F^*`$, with multiplicity, to obtain $`J_h`$. Put $`S_p(J)=|\mathop{\mathrm{Res}}(J,\Phi_p)|`$ and $`m(F)=\log M(F)`$.

For every tolerance $`\eta>0`$ there is a constant $`C_{F,\eta}`$ such that, for every sufficiently large $`h`$, at least half the primes in $`[X,2X)`$ satisfy
```math
              \left|\frac{\log S_p(J_h)}{p-1}-m(F)\right|<\eta
              \qquad\bigl(X\ge C_{F,\eta}\log(2h)\bigr).
```
The exceptional fraction tends to zero if $`h\to\infty`$ and $`X/\log(2h)\to\infty`$. These bounds apply to every exponent, including those chosen to have exceptional behavior at prescribed periods. The constants depend on the seed.

For $`F=X^3-X-1`$ and the minus sign, $`J_h=H_h`$ is the irreducible Salem factor of the Coxeter polynomial of type $`E_{h+2}`$. Let $`\vartheta`$ be the real root of $`F`$. For fixed $`0<\delta<\log\vartheta`$, define $`p_\delta(h)`$ as the first prime $`p`$ with $`\log S_p(H_h)\ge\delta(p-1)`$. Then
```math
           \max_{D\le h\le 2D} p_\delta(h)\asymp_\delta \log D .
```
At an odd prime $`p`$ the maximal number of canonical zero-sum colorings in each reflection section, over all cyclic alphabets, is $`\sqrt{S_p(H_h)}`$. The estimate detects exponential growth in each reflected count. It concerns the whole primitive trace ring. Producing comparable mass at one scalar trace, or uniformly for arbitrary reciprocal inputs approaching measure one, remains open. [Coxeter factorization](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2). [Reflection sections](averaging-reflected-counts-over-prime-cycle-lengths.md).

For example take $`d=\deg H_h=h+O(1)`$ and $`X=\lceil\sqrt d\,\log^2(2d)\rceil`$. For every sufficiently large exponent, a proportion tending to one of the primes in this interval gives $`\log S_p(H_h)/(p-1)\ge\log\vartheta-\eta`$, for any fixed $`\eta>0`$. The full cyclic count dominates the primitive norm. Applying the finite prime-period certificate gives $`\liminf_{h\to\infty}\log M(H_h)\ge\log\vartheta`$. Thus the much shorter prime windows actually attain the criterion on this family. [Collective lower certificate for Mahler measure](how-short-a-cycle-must-be-to-exceed-the-mahler-rate.md#counting-the-periods-with-a-large-excess).

## A common exceptional set for the torus curve

Put $`A(x,y)=yF(x)\pm F^*(x)`$, $`R(x)=\mp F^*(x)/F(x)`$ and $`e(t)=\exp(2\pi i t)`$. The graph of $`R`$ on the unit circle has a real-analytic lift $`\psi:\mathbb R\to\mathbb R`$ with $`e(\psi(t))=R(e(t))`$ and $`\psi(t+1)=\psi(t)+k`$ for an integer $`k`$. A local analytic argument exists everywhere, and successive lifts agreeing up to an integer give the lift on the real line. The graph of $`\psi`$ restricted to $`[0,1]`$ is compact and definable in the polynomially bounded structure of restricted real analytic functions.

The graph contains no connected semialgebraic subset of positive dimension. Such a subset would lie on an arc with a nonzero polynomial relation $`P(t,\psi(t))=0`$. Indeed a semialgebraic subset of the plane with empty interior lies in the zeros of a nonzero polynomial, by a finite polynomial sign description. The relation extends to the entire real line by analyticity. Write $`g(t)=\psi(t)-kt`$. Then $`Q(t,g(t))=0`$ for $`Q(U,V)=P(U,kU+V)\ne0`$. Periodicity gives $`Q(t+j,g(t))=0`$ for all integers $`j`$. For each $`t`$ the polynomial $`Q(U,g(t))`$ is identically zero. At least one nonzero coefficient polynomial in $`V`$ therefore vanishes at every $`g(t)`$. Continuity forces $`g`$ to be constant. This would make $`R(x)`$ a monomial times a constant, impossible because $`F`$ has a nonzero root and $`\gcd(F,F^*)=1`$.

Habegger's Corollary 3 bounds by $`O_F(X^{1/2})`$ the rational points of coordinate heights at most $`2X`$ within distance $`(2X)^{-\lambda}`$ of this graph, for some $`\lambda=\lambda(F)>0`$. Apply it to the finitely many vertical integer translates of the graph needed for arguments in $`[0,1]`$, including a margin of one on each side. At a primitive $`x=e(j/p)`$ and any $`y=e(l/p)`$, we have $`|A(x,y)|=|F(x)|\,|y-R(x)|`$. The minimum of $`|F|`$ on the circle is positive. A small chord therefore gives a comparably small vertical distance from the rational point $`(j/p,l/p)`$ to one of these graphs, with $`1\le j<p`$ and $`0\le l<p`$. Its first coordinate in lowest terms identifies $`p`$. Consequently, outside $`O_F(X^{1/2})`$ primes in $`[X,2X)`$, every such pair satisfies
```math
                             |A(x,y)|\ge X^{-B_F}
```
for a constant $`B_F`$ and all sufficiently large $`X`$. This exception set is independent of $`h`$. [Habegger, *Diophantine Approximations on Definable Sets*, Corollary 3](https://arxiv.org/pdf/1608.04547#page=3).

## Controlling a whole slope up to its nearest point

For an integer $`h`$ and a prime $`p`$, write $`V_{p,h}`$ for averaging over $`(x,x^h)`$ at primitive $`p`$th roots $`x`$. There are integers $`a,b`$ with $`a+bh=0\bmod p`$, $`b\ne0\bmod p`$, and $`|a|,|b|\ll\sqrt p`$. Take two of the first $`1+\lceil\sqrt p\rceil`$ multiples of $`h`$ in the same one of $`\lceil\sqrt p\rceil`$ consecutive bins modulo $`p`$. The primitive sample is equally given by $`(e(bt),e(-at))`$ for $`t=j/p`$, $`1\le j<p`$.

The Laurent polynomial $`A(Z^b,Z^{-a})`$ has boundedly many nonzero coefficients depending only on $`F`$. It cannot vanish identically, since $`R(Z^b)`$ has a pole away from zero and infinity. Shifting by a power of $`Z`$ gives an integer polynomial of degree $`O_F(\sqrt p)`$ and coefficient height at least one. The sparse-polynomial estimate of Dobrowolski bounds the continuous measure of the sublevel $`|A(e(bt),e(-at))|<u`$ by $`C_F u^{c_F}`$ for $`0<u<1`$ and some $`c_F>0`$, uniformly in $`p,h`$. A single monomial has absolute value at least one. For a nonconstant absolute value this sublevel is a union of $`O_F(\sqrt p)`$ intervals: its boundary satisfies a trigonometric polynomial equation of degree $`O_F(\sqrt p)`$, obtained by squaring the absolute value. If the absolute value is constant, orthogonality of its integer coefficients makes that constant at least one. Counting equally spaced points in the intervals and removing $`j=0`$ shows that the primitive sample fraction is $`O_F(u^{c_F}+p^{-1/2})`$. [Dobrowolski, *A Note on Lawton's Theorem*, Theorem 1.1](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/note-on-lawtons-theorem/D75136DCD0531A0DFC6CF88FA8DB9A18).

Put $`G_T=\max\{-T,\log|A|\}`$, with value $`-T`$ at a zero. At every prime outside the common exception set, integrate the sublevel fraction from $`T`$ to $`B_F\log X`$ at $`u=e^{-s}`$. This gives the uniform truncation estimate
```math
       0\le V_{p,h}(G_T-\log|A|)
                 \ll_F e^{-c_F T}+\frac{\log X}{\sqrt X}.
```
On the full two-torus $`\int\log|A|=m(F)`$ by Jensen in the second coordinate and $`|F(x)|=|F^*(x)|`$ on the unit circle. Also $`\int G_T\to m(F)`$ by integrability.

## The price of a short character relation

Choose $`T`$ large in terms of $`F,\eta`$ and uniformly approximate $`G_T`$ by a fixed trigonometric polynomial on the two-torus to error less than $`\eta/10`$. For each nonconstant frequency $`(u,v)`$ in its finite support, the sample average of $`x^u y^v`$ is $`-1/(p-1)`$ unless $`p\mid u+vh`$. For all sufficiently large $`h`$, all these finitely many integers $`u+vh`$ are nonzero, and each has $`O_{F,\eta}(\log(2h)/\log X)`$ prime divisors in the interval. Outside these primes the approximation, truncation estimate and Jensen integral show that $`V_{p,h}(\log|A|)`$ is within $`\eta`$ of $`m(F)`$, upon allowing a smaller tolerance at the preceding choices. Multiplying over all primitive $`x`$ gives the logarithmic resultant of $`X^hF\pm F^*`$ divided by $`p-1`$.

All cyclotomic factors of this specialization have orders bounded in terms of $`F`$, and are simple for sufficiently large $`h`$. At a sufficiently large prime period, their contribution to the log resultant is $`O_F(\log p)`$ by the cyclotomic resultant formula, including order one. This transfers the estimate to $`J_h`$. There are $`\gg X/\log X`$ primes in the interval. The exceptional fraction at a fixed tolerance is therefore at most
```math
               O_{F,\eta}\!\left(\frac{\log X}{\sqrt X}
                                 +\frac{\log(2h)}{X}\right).
```
This gives both prime-density assertions. It also gives convergence in mean absolute error when $`X/\log(2h)\to\infty`$, since $`S_p(J_h)`$ is a positive integer and its normalized logarithm is uniformly bounded above by $`\log(2\|F\|_1)`$ wherever the raw specialization has no primitive zero. Bounded cyclotomic orders exclude such zeros at every sufficiently large $`p`$. [Bound on cyclotomic orders and multiplicities](short-period-groups-of-salem-automorphisms.md#a-prescribed-period-for-every-fixed-nonreciprocal-pisot-seed).

## Exponents attaining the lower bound

These prime periods can also be chosen with alphabet coprime to $`p`$. Differentiating the Coxeter numerator at one gives $`P_h(1)=7-h`$. Thus $`p\mid H_h(1)`$ removes at most $`O(\log(2h)/\log X)`$ additional primes in the interval, which fits the same exception bound. At any remaining odd prime, $`\Phi_p=(X-1)^{p-1}`$ modulo $`p`$ shows that $`S_p(H_h)`$ is prime to $`p`$. Take a cyclic alphabet attaining the reflected count with order prime to $`p`$. Its only constant zero-sum word is zero. Each of the other $`\sqrt{S_p(H_h)}-1`$ words in a chosen reflection section has exact period $`p`$, and they represent different cyclic orbits. If two shifts of the same word satisfy that reflection sign, composing their two reflection identities gives translation by twice the shift difference. For odd $`p`$ a primitive word allows this only when the shifts agree. [Primitive zero-sum group and reflection counts](reflection-sections-of-cyclic-signed-coloring-tensors.md#counting-both-reflection-sections).

For the Coxeter seed $`m(F)=\log\vartheta`$. Taking tolerance smaller than $`\log\vartheta-\delta`$ gives $`p_\delta(h)\ll_\delta\log(2h)`$ for every sufficiently large $`h`$. For the converse choose $`Y=\frac12\log D`$ and impose
```math
                 h\equiv8\bmod 360,\qquad
                 h\equiv1\bmod p\quad(7\le p\le Y,\ p\text{ prime}).
```
The modulus of this system is $`360\prod_{7\le p\le Y}p=\exp((1+o(1))Y)`$ by the prime number theorem, so its congruence class meets $`[D,2D]`$ for all large $`D`$. This gives $`h+2\equiv10\bmod30`$, for which the Coxeter polynomial $`P_h=(X^hF-F^*)/(X-1)`$ is itself irreducible. At $`2,3,5`$ its primitive values agree with those of $`P_8`$, Lehmer's polynomial, whose resultants at all three primes equal one. At every remaining prime $`p\le Y`$, its primitive values agree with those of $`(X+1)\Phi_3(X)`$ since $`XF-F^*=(X+1)(X^3-1)`$. This polynomial has resultant one with $`\Phi_p`$. Hence $`p_\delta(h)>Y`$, giving the claimed worst-case order. [Cyclotomic factors and irreducibility classes](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=3). [Exact subperiod and grid checks](verify_prime_cycle_averaging.gp).
