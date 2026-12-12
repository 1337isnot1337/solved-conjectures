# A boundary estimate for the lower linear sieve

This note supplies the divisor estimates for [the Fourier argument](fourier.md). Throughout the Fourier proof, fix $`0<\rho<1/2`$, allow constants to depend on $`\rho`$ and put $`L=\log N`$, $`\ell=\log L`$, and

```math
D=N/L^{1+\rho},\qquad z=\sqrt N/L^{1/2+\rho}.
```

The letter $`D`$ here is a sieve level. We use $`D_k`$ with a subscript for a gap set.

## Weights and their mean

Write $`\mathcal R(D,z)`$ for 1 and the squarefree products $`d=p_1\cdots p_r`$ with $`z>p_1>\cdots>p_r`$ satisfying

```math
p_1\cdots p_{j-1}p_j^3\lt D\qquad (j\le r,\ j\text{ even}).
```

All such products are below $`D`$. For odd length at least three use the constraint at the previous prime. Give each prime $`p<z`$ an arbitrary forbidden residue $`c_p`$ and let $`c_d`$ be the common residue modulo $`d`$ given by CRT. With $`S`$ the positions in $`[1,N]`$ avoiding every forbidden residue, the function

```math
v(n)=\sum_{d\in\mathcal R(D,z)}\mu(d)\mathbf1_{n\equiv c_d\bmod d}
```

satisfies $`v(n)\le \mathbf1_S(n)`$ on that interval. Indeed, group all omitted inclusion-exclusion terms by the shortest initial string of decreasing primes that fails its inequality. This string has even length. The sum over its arbitrary smaller prime factors is either zero or one for each position meeting the string, so each omitted group is nonnegative.

Put $`K(q)=\sum_{d\in\mathcal R(D,z),\,q\mid d}\mu(d)/d`$ and $`\eta=K(1)`$. We use

```math
\eta\gg\ell/L^2. \tag{1}
```

Here the error in a fixed-ratio linear sieve asymptotic matters. We specify the precise input. In [Iwaniec, *On the error term in the linear sieve*, Acta Arith. 19 (1971), pp. 4–7 and 28](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf), take $`k=1`$, $`y=D`$, $`s=\log D/\log z`$ and $`r=\lfloor\log y\rfloor`$. His $`T_{r,1}(y^{1/s})`$ in the proof of Theorem 1 is precisely the main divisor sum here. This follows from (2.8), Lemma 2 and the choice $`f_i=(y/(p_1\cdots p_i))^{1/3}`$ on p. 6. The truncation by depth is inactive since $`d<D`$ and $`2r>\log D/\log 2`$. The last estimate on p. 28 and the formula on p. 2 give, uniformly for $`2<s\le 3`$,

```math
\frac{\eta}{\prod_{p\lt z}(1-1/p)}
\ge \frac{2e^\gamma}{s}\log(s-1)-O(1/\log D).
```

This uses the estimate for the **main sum** in the proof, before rounding errors for an interval. Now $`s-2=\rho\ell/\log z`$, which proves (1) by Mertens' theorem.

## Reciprocal weight at the boundary

The following estimate allows us to insert or remove small prime factors in a retained string. Uniformly for $`y`$ large, $`2\le u\le\sqrt y`$ and $`V\ge1`$,

```math
\sum_{\substack{d\in\mathcal R(y,u)\\d\ge y e^{-V}}}\frac1d
\ll \frac{(1+V)^7}{(\log y)^2}. \tag{2}
```

We include a proof because an unweighted count of the support near $`y`$ alone would lose an exponential in $`V`$.

Use two states indexed by $`i=e,o`$ for the parity of the number of primes already chosen. The remaining logarithmic budget is $`l`$, the next prime is strictly below $`\exp(l/s)`$, and the permissible ranges of $`s`$ start at 2 and 1 respectively. Thus state $`e`$ starts a lower sieve. State $`o`$ also requires the very next prime cubed to be below $`e^l`$. Put

```math
u_e(s)=s,\qquad u_o(s)=\max(3,s).
```

After a prime $`p<\exp(l/u_i(s))`$ is chosen, the state changes to the opposite parity $`i'`$, the new budget is $`l'=l-\log p\ge l/2`$ and the new ratio is $`t=l/\log p-1`$. The inequalities on the even positions are exactly these rules. If $`A_i(l,s)`$ is the sum of reciprocals of permitted continuations ending with budget at most $`V`$, then

```math
A_i(l,s)=\mathbf1_{l\le V}+
\sum_{p<\exp(l/u_i(s))}\frac{A_{i'}(l',t)}p.
```

Use the positive decreasing functions $`G_e,G_o`$ of [OpenAI, *A quadratic bound for Jacobsthal's function*, Lemma 4.2](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=14), denoted there by $`\phi_e,\phi_o`$. The properties used are continuity on these ranges, faster than polynomial decay and

```math
G_i(s)=\int_{u_i(s)-1}^\infty \frac{t+1}{t^2}G_{i'}(t)\,dt. \tag{3}
```

For sufficiently large $`l`$, a supersolution for the homogeneous recursion is

```math
B_i(l,s)=l^{-2}\left((1-l^{-1/2})G_i(s)+l^{-3/4}(1+s)^{-3}\right).
```

We verify this up to $`s=\delta l`$ for a small fixed $`\delta>0`$ and handle larger ratios directly. In the sum of $`B_{i'}(l',t)/p`$, multiply by $`l^2`$ and use $`l/l'=(t+1)/t`$. For a nonnegative decreasing function $`g(t)\ll(1+t)^{-3}`$ of the forms appearing here the sum of $`g(t)/p`$ can be replaced by

```math
\int_{u_i(s)-1}^{\infty}\frac{g(t)}{1+t}\,dt
```

with error $`O(l^{-1}(1+s)^{-2})`$. In fact, for $`g(t)\ll (1+t)^{-b}`$ with $`b>1`$ the error is $`O_b(l^{-1}(1+s)^{1-b})`$, allowing dependence on the decay constant. To see this, on $`a\le t<2a`$, $`a\ge 1`$, the discrepancy for each partial interval in prime reciprocal measure is $`O(a/l)`$ by Mertens' estimate with error $`O(1/\log x)`$ at endpoint $`x`$. This bound also holds if the interval passes below 2 or is entirely below it. Partial summation and the dyadic sum starting at $`u_i(s)-1`$ give the assertion. The argument works for either endpoint convention.

For the term with $`(1+t)^{-3}`$, the error after the prefactor $`l^{-3/4}`$ is $`O(l^{-7/4}(1+s)^{-2})`$. To compare it with $`l^{-3/4}(1+s)^{-3}`$ one needs care near $`s`$ of order $`l`$. We give that comparison separately below. For the terms with $`G_{i'}`$, use $`b=5`$. The integrated answer from those two terms is

```math
(1-l^{-1/2})G_i(s)-l^{-1/2}
\int_{u_i(s)-1}^\infty
\frac{t+1}{t^2}\left(\sqrt{1+1/t}-1\right)G_{i'}(t)\,dt.
```

On every fixed compact range of $`s`$ the subtracted integral has a positive minimum. It absorbs the errors and the entire $`O(l^{-3/4})`$ polynomial term. For large $`s`$ the polynomial term's integral, without its prefactor, is

```math
\int_{s-1}^\infty (1+1/t)^{11/4}(1+t)^{-4}\,dt
\sim \tfrac13(1+s)^{-3}.
```

Thus for large $`s`$ up to $`\delta l`$, a sufficiently small fixed $`\delta>0`$ makes the sum of this integral and its discrepancy at most $`(3/4)(1+s)^{-3}`$. The $`G`$ errors are smaller than the remaining slack for large $`l`$.

For $`s>\delta l`$ there is a simpler way to close the induction. All primes in a continuation are below $`\exp(1/\delta)`$. Their product is bounded by a fixed constant, so $`A_i(l,s)=0`$ once $`l`$ exceeds $`V`$ plus the logarithm of that constant. No supersolution inequality is needed in this range.

Consequently $`A_i(l,s)\le C(1+V)^7 B_i(l,s)`$ by induction on $`\lfloor l/\log 2\rfloor`$. Start with $`l`$ above a sufficiently large absolute constant so the expression is positive, and use the trivial bound $`A_i\le1+V`$ in the initial range up to twice that constant plus $`2V`$ and the fixed large-$`s`$ allowance. Indeed $`B_i(l,s)\gg l^{-23/4}`$ for $`s\le l/\log2`$. For larger $`l`$ all children have $`l'\ge l/2`$, so lie in the induction range and their integer parameter decreases. Taking $`l=\log y`$ gives (2). In particular, splitting into $`ye^{-j-1}<d\le ye^{-j}`$ gives

```math
\#\mathcal R(y,u)\ll y/(\log y)^2. \tag{4}
```

## Direct verification of the mean near the sifting limit

For clarity we give a second way to establish (1) without reading a main-term estimate out of the proof of a theorem about intervals. Use $`F_e=f`$, $`F_o=F`$, the classical lower and upper functions of the linear sieve. We use their delay equations, monotonicity and faster than polynomial convergence to 1 as in [OpenAI, section 4.1, Lemma 4.1 and Lemma 4.2](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=12). Write $`H_i=F_i-1`$. Then

```math
sH_i(s)=u_i(s)-s-\int_{u_i(s)-1}^\infty H_{i'}(t)\,dt.
```

Indeed $`(sF_i(s))'=F_{i'}(s-1)`$ above the starting ratios 2 and 3. Integrate to infinity. Below 3 in the odd state use $`sF_o(s)=2e^\gamma`$.

Let $`E_i(l,s)`$ be the sum of $`\mu(d)/d`$ over permitted continuations in the same states used for (2). Put $`V(x)=\prod_{p<x}(1-1/p)`$ and

```math
J_i(l,s)= V(\exp(l/s))+\frac{e^{-\gamma}}l\,s H_i(s).
```

The exact recursion is $`E_i(l,s)=1-\sum_{p<\exp(l/u_i(s))} E_{i'}(l',t)/p`$. We show that $`J_i`$ satisfies it with residual $`O(l^{-7})`$. The product terms telescope to $`V(\exp(l/u_i(s)))`$, differing from $`V(\exp(l/s))`$ by $`e^{-\gamma}(u_i(s)-s)/l+O(l^{-7})`$. This is exact when the cutoffs coincide. Otherwise both ratios are bounded and the estimate is Mertens' formula with the classical prime number theorem error. For the corrections, $`t/l'=1/\log p`$ gives

```math
\sum_{p<\exp(l/u_i(s))}\frac{H_{i'}(t)}{p\log p}
=\frac1l\int_{u_i(s)-1}^\infty H_{i'}(t)\,dt+O(l^{-7}).
```

Indeed in the same dyadic comparison as for (2) the prime reciprocal discrepancy on each subinterval with $`a\le t<2a`$ is now $`O((a/l)^7)`$ by the prime number theorem with its classical error. The extra weight $`(1+t)H_{i'}(t)/l`$ has supremum and total variation $`O(l^{-1}a^{-10})`$ there by monotonicity and rapid decay of $`|H_{i'}|`$. Partial summation gives the stated error. Substitution of the integral identity proves the residual bound.

The supersolution above has quantitative slack

```math
B_i(l,s)-\sum_{p<\exp(l/u_i(s))}\frac{B_{i'}(l',t)}p
\gg l^{-11/4}(1+s)^{-3}
```

for large $`l`$ and $`s\le\delta l`$. This follows from the strict gain of order $`l^{-1/2}`$ on compact sets and the fixed fractional saving in the polynomial term elsewhere, before division by $`l^2`$. In particular the slack dominates $`l^{-7}`$. When $`s>\delta l`$ and $`l`$ is large all products of the finitely many possible primes meet every constraint, so $`E_i=V(\exp(l/s))`$ and $`E_i-J_i`$ is smaller than every fixed negative power of $`l`$. On the relevant range $`s\le l/\log2`$ this is $`O(B_i)`$. The same induction as before, starting with a bounded range of large budgets, now gives $`|E_i-J_i|\ll B_i`$ everywhere in the required range.

At the root, $`l=\log D`$, $`s=l/\log z`$, this yields

```math
\eta=\frac{e^{-\gamma}}{\log z} f(s)+O(l^{-2}).
```

As $`f(s)=2e^\gamma\log(s-1)/s`$ on $`[2,4]`$, this also proves (1).

## Small divisors of the support

For each fixed $`A>0`$ and squarefree $`q\le L^A`$,

```math
\left|K(q)-\frac{\mu(q)}{\varphi(q)}\eta\right|
\ll_A \frac{(1+\log q)^9}{\varphi(q)L^2}. \tag{5}
```

For $`q=1`$ the identity is exact. If $`q>1`$, write $`d=bt`$ with every prime of $`b`$ greater than $`q`$ and every prime of $`t`$ at most $`q`$. For squarefree $`d`$ coprime to $`q`$, the indicators of retention of $`d`$ and $`qd`$ can differ only if $`b`$ is retained and $`b\ge D/(tq^3)`$. Otherwise both strings fail in the common prefix, or all the later inequalities hold automatically, since the later primes are at most $`q<z`$. The sum of $`1/d`$ over the differences is at most

```math
\ll \frac{1}{L^2}
\sum_{t:\ P^+(t)\le q}\frac{(1+\log t+3\log q)^7}{t}
\ll \frac{(1+\log q)^8}{L^2}
```

by (2), writing $`P^+`$ for the largest prime factor with $`P^+(1)=1`$. In the last step, take $`\theta=1/(2\log(2q))`$ and dominate the numerator by $`C(1+\log q)^7 t^\theta`$. The Euler product $`\prod_{p\le q}(1-p^{-1+\theta})^{-1}`$ is $`O(1+\log q)`$, since $`\sum_{p\le q}(p^\theta-1)/p=O(1)`$ by partial summation.

Put $`J(q)=\mu(q)K(q)`$. Factoring out $`q`$, replacing the indicator as above, and using inclusion-exclusion for coprimality gives

```math
qJ(q)=\sum_{b\mid q}J(b)+O((1+\log q)^8/L^2).
```

The exact homogeneous solution is $`\eta/\varphi(q)`$. Indeed $`\sum_{b\mid q}1/\varphi(b)=q/\varphi(q)`$ for squarefree $`q`$. After moving $`J(q)`$ on the right to the left, the normalized error $`|\varphi(q)J(q)-\eta|`$ is at most the maximum normalized error on proper divisors plus $`O((1+\log q)^8/L^2)`$. A descending divisor chain has length $`O(1+\log q)`$, proving (5). For nonsquarefree $`q`$, $`K(q)=0`$.
