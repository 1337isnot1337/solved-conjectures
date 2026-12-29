# How many reciprocal factors one signed return can carry

Let $`W=\sum_{j<m}(\xi_j-\xi'_j)T^j`$ for independent fair bits. At $`x\in\mathbb F_p^\times`$ put $`E=-\ln\Pr(W(x)=0)`$ and $`h=E/m`$. For a nonzero signed word $`U`$, discard the initial power of $`T`$ and normalize its leading sign. Write $`C(U)`$ for the monic noncyclotomic part of $`\gcd(U,U^*)`$, with all multiplicities, where $`U^*(T)=T^{\deg U}U(1/T)`$. Write $`H(B)=\ln M(B)`$ and $`H(1)=0`$.

## The entire reciprocal divisor of a single return

There are absolute constants $`K,C,c>0`$. For $`h`$ sufficiently small and $`E`$ sufficiently large, put $`g=\ln(2+1/h)`$ and $`D=\lceil K E/g\rceil`$. Under the single conditioning $`W(x)=0`$, for every $`s\ge0`$ the following hold together except with probability at most $`Ce^{-cE}+e^{-s}`$:
```math
 \begin{gathered}
 W\ne0,\qquad \deg C(W)\le D,\qquad
 \text{every irreducible factor of }C(W)\text{ is reciprocal},
 \\ H(C(W))\le h+C\,h^2/g+s/m .                                      \tag{1}
 \end{gathered}
```
The constants are uniform in $`p,x,m`$. In particular $`E\to\infty`$ and $`h\to0`$ give a single observed word whose entire reciprocal divisor has height at most $`(1+o(1))h`$ with probability tending to one. All tests in (1) take place over the integers.

Conditioning costs $`e^E`$. The zero word costs $`2^{-m}e^E`$. The native inverse-pair bound at height $`2h`$ shows that the probability of any constituent of $`C(W)`$ having height above $`2h`$ is $`O(e^{-cE})`$ after conditioning. It includes two distinct factors exchanged by reversal. Below this height Smyth's bound makes every nontorsion irreducible reciprocal. The extreme nonzero digits make these factors monic units. [Native inverse-pair bound (3)](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#the-rate-for-a-random-word-over-the-integers) · [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169)

The fair reduction of $`W`$ modulo two is uniform on binary polynomials of degree below $`m`$. A monic reciprocal divisor of degree $`d\le m`$ has at most $`2^{\lceil d/2\rceil}`$ possible reductions; each divides this random polynomial with probability $`2^{-d}`$. Thus we can discard reciprocal divisors of degree $`d\ge10E`$ with conditional cost $`O(e^{-cE})`$. For the remaining degrees the Dubickas–Konyagin count of **all** positive-leading integer polynomials of degree $`d`$, nonzero constant coefficient and height at most $`4h`$ is $`\exp[O(dh+\sqrt d)]`$. Their definition and bound include reducible polynomials and repeated factors. [Definition of the count, p. 325](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=1) · [Inequality (5), p. 328](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

If $`H(C(W))>2h`$, take factors one copy at a time until their product $`B`$ first has height above $`2h`$. Then $`2h<H(B)\le4h`$. There are $`\exp[O(Eh+\sqrt E+\ln(2E))]`$ candidates of degree below $`10E`$. Each costs at most $`\exp[-m(H(B)-O(H(B)^3))]`$ before conditioning, by the fair collision bound for a full monic unit polynomial. Summing leaves conditional probability $`O(e^{-cE})`$. We can now take $`B=C(W)`$ itself at height at most $`2h`$. For any such candidate of degree $`d>0`$, its finite native probability also satisfies
```math
 -\ln\Pr(B\mid W)\ \ge\ \frac d2\ln\!\left(1+\frac{m}{2d}\right).      \tag{2}
```
This follows by grouping the powers into blocks of $`d`$ consecutive independent coordinates and applying Hölder to their nonnegative Fourier kernels. The right side increases with $`d`$ and exceeds $`3E`$ at $`d=K E/g`$ for large absolute $`K`$ and small $`h`$. The same sum discards all $`d>D`$. [Fair collision estimate with multiplicities](biased-binary-differences-and-the-largest-polynomial-residue-class.md#a-sharp-coefficientwise-moment-bound-for-one-fair-layer) · [Power-basis estimate (6)](how-two-original-binary-returns-isolate-their-common-algebraic-factor.md#from-sparse-activity-to-the-full-fair-bridge)

If any nonconstant candidate of degree at most $`D`$ and height at most $`2h`$ has a nontorsion factor, Dobrowolski's bound gives $`2h\gg D^{-1/2}`$. Consequently the log count over all these degrees is $`O(Dh+\sqrt D+\ln(2D))=O(Dh)`$. Applying the fair collision estimate again and summing with this smaller count gives (1): the exponent lost before conditioning is at most $`O(Dh+mh^3)`$, which is $`O(mh^2/g)`$ in the populated case. If there is no such candidate only $`C(W)=1`$ remains. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

## A common factor forced by failure at a longer width

Let $`L(p,x)`$ be the first width of a nonzero signed return $`V`$ at $`x`$ with $`C(V)=1`$. Define $`\delta_D`$ as the least positive logarithmic Mahler measure of a monic irreducible unit polynomial of degree at most $`D`$ (take $`+\infty`$ if the set is empty). Take any nonzero width-at-most-$`m`$ return $`U`$ with only reciprocal irreducibles in $`C(U)`$, and let $`t`$ be their number without multiplicity. If $`t=0`$, then $`L(p,x)\le m`$. For $`t\ge1`$, one of the following holds:
```math
 \begin{gathered}
 \text{one irreducible of } C(U)\text{ divides every signed return of width at most }m;
 \\ L(p,x)\le(t+1)m+C(t+1)\ln^4(2(t+1)m).                              \tag{3}
 \end{gathered}
```
Indeed, choose one witness omitting each factor if the first assertion fails. These words and $`U`$ have trivial common reciprocal divisor. For at least three words the padding bound realizes the common divisor at the displayed cost. With only one witness $`V`$, the valuation at the omitted reciprocal factor of $`U(T)U(1/T)`$ is positive and its valuation on $`V(T)V(1/T)`$ is zero. This gives the two-word bound without doubling either width. [Padding bounds (1) and (3)](how-much-padding-a-signed-return-needs-to-remove-accidental-inverse-roots.md#counting-the-excluded-shifts-by-irreducible-factor)

A seed from (1) with a fixed sufficiently large $`s`$ has $`t\ll h/\delta_D`$ whenever $`E\to\infty`$. Thus failure beyond $`O(m[1+h/\delta_D])`$ forces a single common reciprocal factor across the entire original window. Dobrowolski gives $`1/\delta_D\ll(\ln(3D)/\ln\ln(3D))^3`$. In particular the overhead is a bounded multiple of $`m`$ whenever $`h(\ln(3D)/\ln\ln(3D))^3`$ is bounded.

## Keeping the factor at the specified prime

At $`m=\lceil\log_2p\rceil`$, assume $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$ and $`h\to0`$. The observed-atom lift gives a reciprocal nontorsion irreducible $`P`$ with $`P(x)=0\bmod p`$, and a true return is divisible by $`P`$ with conditional probability at least $`e^{-\omega}`$, where $`\omega=Cm\exp[-c\exp(c'/h)]=o(E)`$. Here $`E\gg m/\ln^3(2m)\to\infty`$ by the same degree and height bounds. Choose $`s=2\omega+C_0`$ in (1), with a sufficiently large absolute $`C_0`$. The remaining probability exceeds zero even after imposing divisibility by $`P`$. We obtain a single genuine return $`U`$ satisfying
```math
 P\mid C(U),\qquad \deg C(U)\le D,\qquad
 H(C(U))\le T:=h+C\left(\frac{h^2}{g}+\frac{1+\omega}{m}\right).       \tag{4}
```
[All-mask comparison (2) and original-width divergence](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#one-native-factor-controls-all-its-residue-roots)

Every additional factor or extra copy in (4) costs at least $`\delta_D`$. Thus (3) uses at most $`2+\lfloor (T-H(P))/\delta_D\rfloor`$ words. In particular, if $`T-H(P)<\delta_D`$, then $`C(U)=P`$ with multiplicity one. Either **every original binary endpoint equality lifts at this marked factor** or there is a return of width at most $`2m+O(\ln^4(2m))`$ with no nontorsion inverse pair. The reverse inclusion of equality partitions follows immediately from $`P(x)=0\bmod p`$. Without the surplus hypothesis, any other common factor permitted by (3) has height at most $`T-H(P)`$; the seed alone need not identify which factor is marked. The entire lcm of the common gcd with the marked factor also satisfies the sharper cubic height bound established for deterministic common factors. [Height of the marked lcm, (4)–(5)](when-all-signed-returns-in-overlapping-windows-span-one-polynomial-ideal.md)
