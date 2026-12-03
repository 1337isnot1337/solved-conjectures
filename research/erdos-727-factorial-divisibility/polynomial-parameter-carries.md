# Local divisibility through the length of a smooth polynomial family

**Partial theorem.** Fix a block length $`k\ge1`$, a smoothness exponent $`\eta>0`$, an error tolerance $`0<\xi<1`$, and a constant $`B>0`$. There are positive integers $C,D$ with the following property. Put $`m=Ct^D`$, $`n=m+k`$, $`A=\prod_{j=1}^k(m+j)`$ and $`b(x)=\binom{2x}{x}`$. Every prime divisor of $A$ is at most $`m^\eta`$ for all sufficiently large $t$. For at least $`(1-\xi)T`$ integers $`T\le t<2T`$, once $T$ is sufficiently large, *all* primes $`p\le BT`$ satisfy

```math
v_p(A)\le v_p(b(n)),\qquad 2v_p(A)\le v_p(b(m)).
```

The first test concerns [Erdős #396](https://www.erdosproblems.com/396) at block parameter $`k-1`$, and the second concerns [Erdős #727](https://www.erdosproblems.com/727). Prime divisors larger than $BT$ remain uncontrolled. The cutoff is in the polynomial parameter, of size comparable to $`m^{1/D}`$. In particular $B$ can be chosen to cover every prime coming from a linear polynomial factor. The previously recorded [smooth construction](smooth-blocks.md) imposes conditions at a prescribed finite set of primes.

## The parameters

As in [Balog and Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf), choose pairwise coprime odd $`d_j`$ with $`\varphi(d_j)/d_j<\eta`$ for $`1\le j\le k`$. For each prime dividing $`k!`$, prescribe $`v_p(C)\equiv v_p(j)\pmod{d_j}`$ for every $j$ and take a nonnegative solution at least as large as all the $`v_p(j)`$. This gives $`C/j=a_j^{d_j}`$ with $`a_j`$ integral. For any multiple $D$ of all the $`d_j`$,

```math
m+j=j\prod_{e\mid d_j}\Phi_{2e}(a_jt^{D/d_j}).
```

Each factor has degree at most $`D\varphi(d_j)/d_j<\eta D`$. We will take $D$ arbitrarily large among these multiples. It is then fixed before $T$ tends to infinity.

## Fixed primes and repeated factors

For any fixed prime $p$, failure of either test has density zero in $t$. For Haar-almost every $p$-adic parameter $t$, $`v_p(A)`$ is finite. A Haar-random $p$-adic integer has infinitely many carries in self-addition, since its independent digits have a fixed positive probability of being at least $`\lceil p/2\rceil`$. The same almost-sure property holds for $`Ct^D`$ and $`Ct^D+k`$: away from the derivative zero, the polynomial is locally a scaled $p$-adic isometry. Indeed on a sufficiently small ball the first term of the Taylor difference dominates every higher term. Its preimage on that ball of a set of Haar measure zero has measure zero, by covering the null set by balls and using the fixed distance scaling. The excluded point has measure zero. For arbitrarily close to full measure the inequality in each test is therefore certified by finitely many digits, using compact residue cylinders and then taking a finite union. Integer parameters in $`[T,2T)`$ are asymptotically uniform in each fixed cylinder.

Choose $Z$ larger than all prime divisors of $`CDk!`$ and larger than $`2k`$. For $`p>Z`$ the reductions of $`Ct^D+j`$ have simple nonzero roots. A prime divides at most one block entry. The proportion of parameters for which $`p^2\mid A`$ for some $`Z<p\le BT`$ is at most

```math
kD\sum_{p>Z}p^{-2}+O_{k,D,B}(1/\log T).
```

Indeed Hensel lifting gives at most $D$ classes modulo $`p^2`$ per entry, and each contains at most $`T/p^2+1`$ parameters. In the remaining cases, $`v_p(A)=1`$ whenever $`p\mid A`$. Writing $`m+j\equiv0\pmod p`$, the units digit of $m$ gives a carry. At each level $`h\ge2`$, the residues of $`m+j`$ modulo $`p^h`$ are multiples of $p$ at distance at least $`p/2`$ from the midpoint. When $`p^2\nmid A`$ these residues are also at least $p$ from either end. Translating by up to $k$ preserves the carry at that level for $m$, $`m+j`$ and $n$. Consequently a single higher carry for $n$ suffices for both tests.

## Primes up to a small power of the parameter

Write $`\delta=1/D`$, taking $`D\ge8`$. For $`Z<p\le T^\delta`$ let $`H=\lfloor\log T/(2\log p)\rfloor`$. In a fixed root class modulo $p$, the polynomial $`Ct^D+k`$ maps the lifts modulo $`p^H`$ bijectively onto the lifts of its first digit, by its unit derivative. A lack of higher carries forces each of digits $1$ through $`H-1`$ to be smaller than $`\lceil p/2\rceil`$ (indices start at zero). The proportion in uniform lifts is at most $`(2/3)^{H-1}`$. Complete periods modulo $`p^H\le\sqrt T`$, with a possible final partial period bounded by a full one, give a proportion at most $`2kD(2/3)^{H-1}/p`$ of failures.

Sum in ranges $`T^{u/2}<p\le T^u`$ with $`u=2^{-l}/D`$ for $`l\ge0`$. The reciprocal prime sum in each such range is bounded by an absolute constant, by the standard bound $`\pi(x)\ll x/\log x`$ and partial summation (with a larger absolute constant for small endpoints). Thus the total upper bound is $`O(kD\exp(-cD))`$ for an absolute $`c>0`$.

## The middle range

Put $`\epsilon=D^{-1/2}`$ and choose $`J=\lceil2/\epsilon\rceil+2`$. For $`T^\delta<p\le T^{1-\epsilon}`$, fix a root $`r\pmod p`$ of one block entry and write $`t=r+ps`$. The interval of allowed $s$ has length $`L\asymp T/p`$. The vector with coordinates

```math
\left\{\frac{C(r+ps)^D+k}{p^h}\right\},\qquad J\le h\le D+1,
```

is asymptotically equidistributed on the unit cube, uniformly in $p$ and $r$. To see this, take any fixed nonzero integer frequency vector and let $h$ be its largest nonzero coordinate index. Modulo integer polynomial terms, the phase is a polynomial in $s$ of degree $`a=h-1`$ with leading coefficient

```math
\frac{b_h C\binom{D}{a}r^{D-a}}{p},
```

whose reduced denominator is $p$ once $T$ is large. Lower coordinates contribute only integers in degree $a$. By the classical Weyl inequality (for instance Vaughan, *The Hardy–Littlewood Method*, Lemma 2.4), the normalized exponential sum is

```math
\ll_{a,\nu} L^\nu (p^{-1}+L^{-1}+pL^{-a})^{1/2^{a-1}}.
```

Here $`p\ge T^\delta`$, $`L\gg T^\epsilon`$, and $`pL^{-a}\ll_D T^{1-\epsilon-a\epsilon}`$ decays by a fixed power. A sufficiently small $`\nu>0`$ gives a uniform power saving for this frequency. Finite trigonometric majorants and minorants for boxes give uniform equidistribution. Kummer's formula identifies a carry at level $h$ with the corresponding fractional part being at least $`1/2`$. The failure box has volume $`2^{-(D+2-J)}`$. Summing the root counts times $`T/p+1`$ and using Mertens' theorem, the upper limit of the exceptional proportion is at most

```math
kD\,2^{-(D+2-J)}\log((1-\epsilon)/\delta).
```

## The top of the parameter range

For $`T^{1-\epsilon}\lt p\le BT`$, discard every parameter with $`p\mid A`$. Since the multiplicative group of the prime field is cyclic, each binomial has at most $`\gcd(D,p-1)`$ roots. For fixed $D$, Mertens' theorem in fixed arithmetic progressions and $`\gcd(D,p-1)=\sum_{e\mid D,\ e\mid p-1}\varphi(e)`$ yield

```math
\sum_{T^{1-\epsilon}\lt p\le BT}\frac{\gcd(D,p-1)}{p}
=\tau(D)\log(1/(1-\epsilon))+o(1).
```

The incomplete-period error is at most $`kD\pi(BT)/T=o(1)`$. This top range therefore costs at most $`k\tau(D)\log(1/(1-\epsilon))+o(1)`$. Since $`\tau(D)=D^{o(1)}`$, this tends to zero as we enlarge $D$.

First choose the multiple $D$ so large that the small, middle, and top bounds together are below $`\xi/2`$. Next take $Z$ large enough to make the prime-square sum below $`\xi/4`$. For sufficiently large $T$ the fixed-prime and limiting errors fit in the remaining allowance. This proves the partial theorem.
