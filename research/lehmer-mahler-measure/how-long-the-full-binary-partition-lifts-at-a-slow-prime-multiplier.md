# How long the full binary partition lifts at a slow prime multiplier

Let $`p`$ be an odd prime, $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$ and $`x\in\mathbb F_p^\times`$. For an element $`z`$ of a field let $`S_j(z)`$ consist of the binary sums of $`1,z,\ldots,z^{j-1}`$. Write $`Y_j(z)=|S_j(z)|`$ and $`V_j(z)=|S_j(z)-S_j(z)|`$. For two independent uniform binary words of length $`n`$ put $`E=-\ln\Pr(W(x)=W'(x))`$ and $`h=E/n`$. A signed word has coefficients in $`\{-1,0,1\}`$. Let $`L(p,x)`$ be the least width of a nonzero signed return at $`x`$ that has no nontorsion inverse pair among its complex roots. Initial powers of $`T`$ can be stripped since $`x\ne0`$. [The signed reversal test](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md)

There are absolute $`C,c,h_0>0`$ and a common set of primes omitting at most $`O(X\exp[-c(\ln\ln X)^2])`$ primes on every sufficiently large dyad $`X<p\le2X`$. On this set the following holds simultaneously at every mark of order greater than $`\sqrt p`$ with $`h\le h_0`$. Put
```math
 B=Q-C\big((\ln(2n))^2+E^2/n\big),\qquad
 J=\max_{1\le j\le n} j\left\lfloor\frac{B}{\ln V_j(x)}\right\rfloor .
                                                                        \tag{1}
```
There is a marked reciprocal nontorsion algebraic unit $`\alpha`$ such that **every** signed word of width at most $`J`$ vanishes at $`x`$ exactly when it vanishes at $`\alpha`$. Thus the original binary words have the same full partition by endpoint at these widths, and $`L(p,x)>J`$. Along every eligible sequence with $`h\to0`$, the term $`j=n`$ gives
```math
       L(p,x)>(1-o(1))\frac{nQ}{\ln V_n(x)},\qquad
       L(p,x)\gg \frac{n}{h\ln(2+1/h)} .                                \tag{2}
```
In particular a single passing word of width $`A n`$ for $`A\ge1`$ forces $`E/n\gg 1/[A\ln(2+A)]`$ at every eligible mark on this prime set, irrespective of its coefficient weight. A uniform fixed $`A`$ for all these marks remains open. The earlier fixed-width sieve protects the original partition; here the available width depends on the observed signed support. [Fixed-width rank catalogue and partition sieve](the-density-of-slow-multipliers-at-orders-near-the-square-root.md#a-catalogue-selected-by-measured-rank)

## One norm for each distinct signed value

For each of the at most two original widths on a dyad, group marks by the integer $`s=\lceil E\rceil`$. The observed-atom inverse provides a marked irreducible monic unit polynomial $`P`$ of degree $`d\ll s/\ln(2+n/s)`$ and log Mahler measure $`H\ll s/n`$, with native collision cost $`E_n(\alpha)\le 2s`$ when $`h_0`$ is sufficiently small. Here marking means $`P(x)=0\bmod p`$, so evaluation at $`x`$ factors through $`\mathbb Z[\alpha]`$. The order assumption rules out torsion, and Smyth's nonreciprocal gap makes $`P`$ reciprocal. In a fixed budget the catalogue with these caps has at most $`\exp[C_0(1+s^2/n)]`$ members, independent of the prime. One may retain just the members satisfying the native collision inequality. [Observed-atom comparison and source count](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#one-native-factor-controls-all-its-residue-roots)

The largest number of native sites with distinct binary subsums is at most $`2s/\ln2`$: conditioning on all other bits bounds every atom by the reciprocal of the number of such subsums. The binary shattering bound then gives
```math
 \ln V_n(\alpha)\le2\ln Y_n(\alpha)\le C_1s\ln(2+n/s).
```
Indeed the lexicographically first representatives of the binary outputs can shatter only sets with distinct subsums. Also $`V_j(\alpha)\ge Y_j(\alpha)\ge\exp[jI(H)]`$ by the finite largest-atom estimate, with $`I(H)\asymp H`$ at small heights. Dobrowolski gives $`H\gg(\ln(2n))^{-3}`$ here. [Native finite atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For each retained $`P`$ put $`B_s=\ln X-K[(\ln(2n))^2+s^2/n]`$ with a sufficiently large absolute $`K`$. Let $`M_P`$ be the last width with $`\ln V_{M_P}(\alpha)\le B_s`$. This exists, covers $`n`$ and is $`O(n\ln^3(2n))`$ by the preceding bounds and a sufficiently small $`h_0`$. For each distinct nonzero native signed value at width $`M_P`$, select one signed representative $`F`$ and discard the primes dividing its norm. All representatives of that value have identical reductions at any marked root. Its log absolute norm is at most $`d\ln M_P+(M_P-1)H`$. Also protect all differences of two distinct signed values at width $`n`$ by the same argument, using coefficient norm at most $`2n`$. The extra $`V_n(\alpha)^2`$ cases cost at most $`e^{B_s}`$ by reducing $`h_0`$. Each norm costs at most polynomially many dyadic primes. Summation over the catalogues, budgets and widths gives $`O(X\exp[-c(\ln\ln X)^2])`$ exceptions. Removing these on dyads with endpoints powers of two gives the same bound on arbitrary dyads by covering them with at most two of the former. The resulting primes have relative density one.

At a surviving mark all signed return tests agree through $`M_P`$ by zero padding. The extra differences give $`V_j(x)=V_j(\alpha)`$ for every $`j\le n`$. For each such $`j`$ the signed values over $`k`$ disjoint consecutive blocks number at most $`V_j(\alpha)^k`$. Taking $`k=\lfloor B/\ln V_j(x)\rfloor`$ has $`k\ln V_j(\alpha)\le B_s`$ for the larger absolute $`C`$ in (1), allowing for $`Q-\ln X\le\ln2`$ and the ceiling in $`s`$. Hence $`kj\le M_P`$. At width $`M_P`$ every nonzero returning word contains $`P`$, so its reversal shares the same nontorsion factor. This proves (1). The shattering bound gives $`\ln V_n(x)\ll nh\ln(2+1/h)`$. When $`h\to0`$ this is $`o(Q)`$, so taking the integer part preserves the leading coefficient in (2). For all $`h\le h_0`$ it costs at most a constant factor. Inverting $`h\ln(2+1/h)\gg1/A`$ gives the asserted pointwise bound; marks with $`h>h_0`$ already satisfy it.

## When the degree and discriminant remove the logarithmic loss

At a selected source put $`\Delta_+=\max(0,d\ln d-\ln|\mathop{\mathrm{disc}}P|)`$. For $`m\ge d`$,
```math
          \ln V_m(\alpha)\le (m-1)H+d\ln(Cm/d)+\Delta_+/2.               \tag{3}
```
In the integral power basis put the columns $`1,\alpha,\ldots,\alpha^{m-1}`$ into a real matrix $`A`$ and form the zonotope $`Z=A[-1,1]^m`$. The first $`d`$ columns are the standard basis. Unit cubes centered at the integral signed values thus have disjoint interiors and lie in $`2Z`$. The volume formula for a zonotope gives $`\mathop{\mathrm{vol}}(2Z)=4^d\sum_{|I|=d}|\det A_I|`$; it also follows by adjoining successive segments, each adding its length times the orthogonal projection volume. By Cauchy–Schwarz and Cauchy–Binet the sum is at most $`\binom md^{1/2}\det(AA^{\mathsf T})^{1/2}`$. The embedding matrix of the power basis has determinant of absolute value $`|\mathop{\mathrm{disc}}P|^{1/2}`$. After transforming the columns, the squared norm of any row belonging to a conjugate $`z`$ is at most $`m\max(1,|z|)^{2(m-1)}`$. Hadamard on the complex row Gram matrix and $`\binom md\le(\mathrm e m/d)^d`$ prove (3).

In particular on any slow sequence in (1), if $`\Delta_+\le(2-\epsilon)Q`$ for fixed $`\epsilon>0`$, then $`M_P\gg_\epsilon n/h`$. Take $`m=\lfloor c_\epsilon n/h\rfloor`$. The degree cap yields $`d\ln(Cm/d)=O(nh)=o(Q)`$ and $`mH\le Cc_\epsilon n`$, so (3) lies below $`B_s`$. More precisely, if
```math
          d\ln\!\left(2+\frac{Q}{dH}\right)+\Delta_+=o(Q),
          \qquad\text{then}\qquad M_P\ge(1-o(1))Q/H.                   \tag{4}
```
Use (3) at $`m=\lfloor(1-\epsilon)Q/H\rfloor`$ for each fixed $`\epsilon>0`$, then send $`\epsilon`$ to zero. There is also a direct every-prime case. If $`h\le c\ln\ln n/\ln n`$ with sufficiently small absolute $`c`$, then at $`m=\lfloor c' n/h\rfloor`$ the original norm bound $`d\ln m+(m-1)H<Q`$ already protects every signed word. Indeed $`h\ge(\ln2)/n`$ from the first bit, and the degree cap gives $`d\ln m\ll nh\ln n/\ln(2+1/h)`$; choose $`c`$ and then $`c'`$ small.

## A passing return from a large finite endpoint set

For every odd prime, every nonzero $`x`$ and every $`k\ge1`$ one has
```math
 Y_k(x)>p/2\ \Longrightarrow\ L(p,x)\le2k+2,\qquad
 L(p,x)\le 2k\left\lceil\frac{p-1}{2(Y_k(x)-1)}\right\rceil+2.          \tag{5}
```
Take all sites from $`0`$ through $`2k+1`$ except $`k`$, and give the two remaining intervals coefficients in $`\{-1,1\}`$. Each signed endpoint set is an affine image of $`S_k(x)`$ or $`S_{k+1}(x)`$. If both contain more than half the field, one can choose the signs to make the total zero. Every resulting polynomial $`F`$ has the same reduction $`D=T^k+\sum_{j=0}^{2k+1}T^j`$ modulo two. With $`D^*=T^{2k+1}D(1/T)`$ we have $`D+D^*=T^k(1+T)`$ and $`D(0)=D(1)=1`$. Thus $`D,D^*`$ are coprime; any common integral factor of $`F,F^*`$ would retain its degree modulo two by monicity up to sign. This word passes the reversal test. For the second inequality, Cauchy–Davenport on $`t`$ successive $`k`$-blocks gives $`Y_{tk}(x)\ge\min(p,1+t(Y_k(x)-1))`$. The stated ceiling makes this greater than $`p/2`$.

## The original width for most multipliers

Write $`D(m)=(\ln\ln m/\ln m)^3`$ for sufficiently large $`m`$. There are absolute $`c,C>0`$ such that, at **every** sufficiently large odd prime, all but at most $`Cp\exp[-c nD(n)]`$ nonzero multipliers satisfy
```math
           \frac{\ln p-CnD(n)}{\ln3}\ \lt\ L(p,x)\ \le n+1.             \tag{6}
```
The upper bound improves to $`n`$ with the same form of within-prime exception count on a common set of primes omitting $`O(X\exp[-cN D(N)])`$ primes on each large dyad $`X<p\le2X`$, where $`N=\lceil\log_2X\rceil`$. Both statements count multipliers of all orders. They leave open a uniform upper bound $`L(p,x)=O(n)`$ for every high-order multiplier at the primes they cover.

Let $`U`$ be the difference of two independent fair binary words of width $`m`$, and put $`u_m(x)=\Pr(U(x)=0)`$. At a mark with $`L(p,x)>m`$, every nonzero returning word has a nontorsion inverse pair among its complex roots. Each nonzero signed word has at most $`m-1`$ residue roots. Summing its actual probability gives
```math
 \sum_{x:\,L(p,x)>m}\bigl(u_m(x)-2^{-m}\bigr)
 \le (m-1)\Pr\bigl(U\ne0,\ U\text{ has a nontorsion inverse pair}\bigr).
                                                                          \tag{7}
```
After trimming the initial monomial, a nonzero signed word is monic up to sign with unit constant term. Each nontorsion root therefore has log Mahler measure at least $`c_0D(m)`$ by Dobrowolski, uniformly in its degree below $`m`$. For bounded degrees use the positive finite-degree gap. The native reciprocal-pair probability estimate at height $`c_0D(m)`$ bounds the probability in (7) by $`C\exp[-c_1mD(m)]`$. It covers a reciprocal factor as well as two distinct mutually reciprocal factors. [Native inverse-pair probability, (3)](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#the-rate-for-a-random-word-over-the-integers)

Cauchy–Schwarz gives $`u_m(x)\ge1/p`$. At $`m=n+1`$ each summand in (7) is thus at least $`1/(2p)`$. At $`m=n`$ the lower bound is $`(1-p/2^n)/p`$. The factor $`m-1`$ in (7) is absorbed by decreasing $`c_1`$. For the exact-width assertion discard primes with $`1-p/2^n<\exp[-c_2nD(n)]`$ for a sufficiently small $`c_2>0`$. On a dyad the discarded integers lie in at most two intervals immediately below powers of two, each of length $`O(X\exp[-c_3ND(N)])`$. The remaining concentration bound follows from (7).

For the lower bound in (6) take $`j=\lfloor(\ln p-CnD(n))/\ln3\rfloor`$. At most $`(j-1)3^j`$ marks are roots of any nonzero signed word of width at most $`j`$, by zero padding and the same root count. This proves (6).
