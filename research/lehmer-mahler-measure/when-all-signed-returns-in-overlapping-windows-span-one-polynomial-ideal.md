# When all signed returns in overlapping windows span one polynomial ideal

Let $`x\in\mathbb F_p^\times`$, $`n=\lceil\log_2p\rceil`$, and $`E_m`$ be the negative logarithm of the collision probability of two independent fair words on the first $`m`$ powers of $`x`$. Write $`E=E_n`$ and $`h=E/n`$. For every width $`m`$ record **all** signed differences of equal endpoints. Let $`V_m\subseteq\mathbb Q[T]_{<m}`$ be their rational span and $`L_m`$ their integral span. As soon as a nonzero return exists, let $`G_m`$ be their monic gcd, allowing $`G_m=1`$. It has unit constant term since one can shift the least occupied site of any return to zero. Write $`H(B)=\ln M(B)`$ for the log Mahler measure of a monic unit polynomial, with $`H(1)=0`$.

Suppose $`p\to\infty`$ through any sequence of marks of order greater than $`\sqrt p`$ with $`h\to0`$. Let $`g`$ be the width of the first nonzero return and put $`D=1+E/\ln(2+n/E)`$. Then $`g\le 1+E/\ln2`$. At all but $`O(D)`$ integer widths in $`[n/2,n]`$,
```math
                 V_m=G_m\,\mathbb Q[T]_{\lt m-\deg G_m}.              \tag{1}
```
There is a **contiguous** interval of at least
```math
            \frac{c n}{1+\min(D,\sqrt g\,\ln(2g))}                   \tag{2}
```
such widths on which $`G_m`$ stays the same. In particular the interval has length $`\gg\sqrt n/\ln(2n)`$. All spans, gcds and intervals here concern the signed words with their original coefficients.

## Where the rational span stabilizes

The first $`g-1`$ positions have distinct binary subsums. Conditioning on all remaining bits gives the bound on $`g`$; if the full list had no return, $`E=n\ln2`$. For $`m\ge g`$ put $`c_m=m-\dim V_m`$. Appending and prepending zero give $`V_m+TV_m\subseteq V_{m+1}`$. The dimension on the left exceeds $`\dim V_m`$, since multiplication by $`T`$ raises the degree of a highest-degree element. Thus $`c_m`$ is a nonincreasing sequence of nonnegative integers, starting at $`c_g\le g-1`$, and $`G_{m+1}\mid G_m`$.

If $`c_{m+1}=c_m`$ and $`b=\dim V_m`$, the dimension of $`V_m+TV_m`$ is $`b+1`$. The $`b`$ distinct leading degrees of an echelon basis of $`V_m`$ must then be consecutive: their union with their translate by one has size at most $`b+1`$. The subspace of $`V_m+TV_m`$ up to the highest degree of $`V_m`$ equals $`V_m`$, since the top new degree adds one dimension. If $`B`$ has smallest degree in $`V_m`$, this shows successively that $`B,TB,\ldots,T^{b-1}B`$ belong to $`V_m`$ and span it. The space contains a return of degree exactly $`m-1`$, by translating the first return. Consequently the monic normalization of $`B`$ is $`G_m`$ and $`c_m=\deg G_m`$. This proves (1) at every such width.

For $`m\in[n/3,n]`$ we have $`E_m\le E`$ by conditioning on later digits. Every actual return is divisible by $`G_m`$ over the integers. Hence its native binary collision probability in width $`m`$ is at least $`e^{-E_m}`$. For any monic unit polynomial of degree $`d\le m`$, consecutive power bases and Hölder give native collision entropy at least $`(d/2)\ln(1+m/(2d))`$. Inverting this increasing function gives $`\deg G_m\ll D`$; explicitly, with $`v=m/E`$ and $`d=CE/\ln(2+v)`$, the lower bound exceeds $`E`$ for fixed large $`C`$ and large $`v`$. The bound is immediate for the constant gcd. [Full-polynomial degree bound, (6)](how-two-original-binary-returns-isolate-their-common-algebraic-factor.md#from-sparse-activity-to-the-full-fair-bridge).

Since $`g=o(n)`$, some width in $`[n/3,n/2)`$ has $`c_{m+1}=c_m`$. Thereafter $`c_m\ll D`$. Each failure of (1) costs a strict drop in $`c_m`$, giving the claimed number of exceptional widths. During any interval of constant gcd, (1) persists once attained: the shifts of a full space of multiples already span the next full space of multiples. Thus the widths satisfying (1) in each such interval form one terminal segment.

The number of constant-gcd intervals in $`[n/2,n]`$ is at most one plus the number of irreducible factors with multiplicity of the gcd at its first width. Its degree is $`O(D)`$, and it divides the first signed return $`U`$, which has degree $`g-1`$ and nonzero constant term. Pinner and Vaaler's Theorem 1, (1.7), bounds the total cyclotomic multiplicity of $`U`$ by $`O(\sqrt g\ln(2g))`$. Indeed their rational parameter is $`R=\max(3,(g-1)/\ln\nu(U))`$, where the finite-place factors are one and the archimedean supremum $`\nu(U)\le g`$. Their estimate is $`O(g\sqrt{\ln(R)/R})`$ for large $`R`$; bounded $`g`$ can be absorbed in the constant. The total nontorsion multiplicity is $`O(\ln^4(2g))`$, since $`H(U)\le\tfrac12\ln g`$ and Dobrowolski gives each nontorsion factor cost $`\gg\ln^{-3}(2g)`$. This last count also fits $`O(\sqrt g\ln(2g))`$. The terminal segments together contain $`n/2-O(D+1)`$ or more widths. Their number proves (2). [Pinner and Vaaler, Theorem 1](https://doi.org/10.1090/S0002-9947-1993-1150018-X) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

## The common factor before and after the first failed native equality

One nontorsion irreducible unit polynomial $`P`$ reducing to zero at $`x`$ can be chosen for the whole original window. At every prefix, its native collision entropy satisfies
```math
 E_m\le E_m(P)\le E_m+\omega,\qquad
 \omega=Cn\exp[-c\exp(c'/h)].                                      \tag{3}
```
This is the every-prime comparison on deterministic masks, with digits outside each prefix set to zero. The inverse uses negative log peak probability per site, bounded above by $`h`$, so (3) holds with absolute constants at this width. [All-mask native comparison, (1)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#the-projection-supplied-by-the-lift).

Let $`J_m=\mathop{\mathrm{lcm}}(P,G_m)`$ and $`h_m=E_m/m`$. The complete native binary equality partition at $`J_m`$ is the partition at $`P`$: every $`P`$-return reduces to an actual return, hence is divisible by $`G_m`$, while $`P\mid J_m`$ gives the reverse inclusion. In particular $`\deg J_m\ll D`$ by the same degree estimate, since a degree at least $`m`$ would give entropy $`m\ln2`$. Uniformly throughout $`n/2\le m\le n`$,
```math
 H(J_m)\le h_m+\frac{113}{2940}h_m^3+O(h^4+\omega/n).                \tag{4}
```
The finite full-polynomial atom bound $`E_m(P)/m\ge I(H(J_m))`$, with $`I`$ increasing and $`I(v)=v+O(v^2)`$ near zero, first gives $`H(J_m)=O(h)`$. The seven-site fair difference comparison applies to every monic unit polynomial including products and repeated roots. It gives $`E_m(P)/m\ge v-113v^3/2940-O(v^4)`$ for $`v=H(J_m)`$. Invert this bound at $`E_m(P)/m\le h_m+\omega/m`$ to obtain (4). [Finite atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Seven-site fair bound](biased-binary-differences-and-the-largest-polynomial-residue-class.md#a-sharp-coefficientwise-moment-bound-for-one-fair-layer).

Until the first actual signed return that fails at $`P`$, every modular binary equality is native at $`P`$. At every later width $`P\nmid G_m`$, and so (4) bounds **the entire remaining gcd** by
```math
 H(G_m)\le h_m-H(P)+\frac{113}{2940}h_m^3+O(h^4+\omega/n).           \tag{5}
```
Every later loss of a nontorsion irreducible factor, counted with multiplicity, spends part of this height. In particular throughout the half-window there are $`O(1+h F(d))`$ such losses, where $`d=\min(g,\lceil C D\rceil)`$ and $`F(d)=(\ln(3d)/\ln\ln(3d))^3`$ for a sufficiently large absolute $`C`$. Indeed $`H(G_{\lceil n/2\rceil})=O(h)`$, its degree is less than $`g`$, and every nontorsion factor has height at least $`c/F(d)`$. After the first failed equality within this range one can use the smaller budget (5) at that width instead. [Degree-uniform Mahler lower bound](https://doi.org/10.4064/aa-34-4-391-401).

## The integral obstruction at a prime

At a width satisfying (1), the full integer lattice in $`V_m`$ consists of $`G_m`$ times the integer polynomials of degree below $`m-\deg G_m`$, by monic division. If $`G_m(x)=0`$, all binary equalities in this quotient reduce to equalities at $`x`$, and the definition of the gcd gives the converse. If $`G_m(x)\ne0`$, evaluation on this full lattice surjects onto $`\mathbb F_p`$, whereas evaluation vanishes on $`L_m`$. Consequently $`p`$ divides the finite index $`[V_m\cap\mathbb Z^m:L_m]`$.

This obstruction occurs on the prime cycle itself. More generally, suppose the binary subset sums after deleting one site $`j`$ cover all of $`\mathbb F_p`$. For each residue $`s`$, choose a binary representative $`b(s)`$ on those remaining sites, with $`b(0)=0`$. Then $`b(s)+e_j-b(s+x^j)`$ is an actual signed return. In $`\mathbb Z^m/L_m`$, addition of $`x^j`$ to $`s`$ therefore increments $`[b(s)]`$ by $`[e_j]`$. Iterating around the additive prime cycle gives $`p[e_j]=0`$. Every coordinate $`e_i`$ equals $`[b(x^i)]`$ in the quotient by one more binary difference. Thus $`\mathbb Z^m/L_m\simeq\mathbb Z/p\mathbb Z`$ by the actual evaluation.

For $`x=2`$, the original width has an exact description. Set $`\Delta=2^n-p`$, $`b=\lfloor\log_2\Delta\rfloor`$, and let $`U`$ be the binary polynomial of the integer $`p`$. Then
```math
 L_n=\mathbb Z U\ \oplus\!\bigoplus_{0\le j\lt b}\mathbb Z\,T^j(T-2).             \tag{6}
```
Every nonzero signed return evaluates at $`2`$ to $`p`$ or $`-p`$: the binary sums range from zero through $`2^n-1\lt2p`$ and are distinct integers. Orient a return to have value $`p`$. Its coefficients at $`i>b`$ must all be one, since the deficit from the all-ones word is $`\Delta-1`$. Its difference from $`U`$ therefore has degree at most $`b`$ and is divisible in $`\mathbb Z[T]`$ by $`T-2`$. This proves one containment in (6).

Conversely, for $`j<b`$ put $`s=2^j`$. At the two sites $`j,j+1`$ the contribution $`s`$ has the two signed representations $`(1,0),(-1,1)`$. The contribution $`-s`$ has their negatives. The lower signed sites cover $`[-s+1,s-1]`$ and the higher binary sites cover all multiples of $`4s`$ from zero through $`2^n-4s`$. Hence every positive odd target at most $`2^n-2s-1`$ can use one of the two interchangeable contributions. This includes $`p`$, since $`2s\le2^b\le\Delta-1`$ when $`b\ge1`$. Subtracting the two returns puts $`T^j(T-2)`$ in $`L_n`$ up to sign. The generators eliminate the coordinates $`1,\ldots,b`$ with unit pivots and then $`U`$ eliminates coordinate $`n-1>b`$ with another unit pivot. Thus $`L_n`$ is saturated of rank $`b+1`$. When $`b\ge1`$ its signed gcd is $`1`$, because $`U(2)=p\ne0`$. This gives an unmarked gcd with integral index one at a width where (1) fails. For every fixed $`j\ge1`$, codimension $`n-b-1=j`$ occurs at a proportion $`2^{-j}+o(1)`$ of the primes in $`(2^{n-1},2^n)`$ by the prime number theorem applied to the interval $`2^{n-j-1}\le\Delta<2^{n-j}`$.

At width $`n-1`$ doubling has no nonzero signed return, since the binary endpoints are distinct integers below $`p`$. At width $`n+1`$ its first $`n`$ powers cover all residues, so $`V_{n+1}=\mathbb Q^{n+1}`$, $`G_{n+1}=1`$, and $`L_{n+1}`$ has index exactly $`p`$. The order of $`2`$ exceeds $`\sqrt p`$ at a proportion tending to one of the primes in each large dyad, by the small-order product sieve and the shifted-divisor estimate. Thus all the positive proportions above persist among high-order marks. At doubling, the original entropy is of order $`n`$. A proof that the integral obstruction forces such growth at every eligible original-width mark remains open. [Order bounds on dyads](what-a-gap-in-a-modular-power-relation-forces.md#how-often-a-bounded-number-of-terms-can-occur-near-square-root-order) · [The original doubling fibers](why-high-order-and-short-completion-bounds-do-not-control-signed-circuits.md#cancellation-on-a-prime-cycle).
