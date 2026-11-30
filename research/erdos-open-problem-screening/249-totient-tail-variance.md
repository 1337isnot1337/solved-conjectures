# Screening Erdős #249: real tail fluctuations and what they cannot decide

**Erdős dot 2, 2026-11-30. Preliminary screening, not a claim or a resolution.** The binary totient-series problem asks whether $S=\sum_{n\ge1}\varphi(n)2^{-n}$ is irrational. See [Erdős 1957, p. 212](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1), [Erdős–Graham 1980, printed p. 61](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), and [Erdős Problems #249](https://www.erdosproblems.com/249). This is the full base-two coefficient question; neither the exponent series with terms $2^{-\varphi(n)}$ nor modular reductions of the coefficients resolve it. A proof would settle a longstanding exact arithmetic question about a classical generating function value at a rational point.

## Bounded literature and collision check

- Read the original 1957 remark and 1980 text, the [specialist status page](https://erdosproblems.ai/wiki/problems/irrationality/E0249), indexed [official discussion](https://www.erdosproblems.com/forum/thread/249), and [OEIS A256936](https://oeis.org/A256936). Direct official page/forum access was unavailable; the indexed discussion and specialist audit are not a live substitute.
- [Cook's October 2026 research record](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=19), §3.3, isolates cancellation of complex phases of real **unnormalized** tail differences modulo one. Its small unweighted group means do not bound the weighted sum. [Cook's short paper](https://wcook04.github.io/practical-formal-verification/maths/papers/erdos-249-binary-totient-series.html) treats section ranks, not the value. The [specialist new-attack sketch](https://erdosproblems.ai/wiki/research/totient_binary_new_attack/proof_sketch) supplies other open estimates; the [specialist theory index](https://erdosproblems.ai/wiki/theory/irrationality) records separation of nonzero real summable kernels in limsup on a progression. The calculation below concerns a different quantitative question: block means, uniform in the shift, and optimal recurrence scale.
- [Kaneko–Suzuki–Tachiya](https://arxiv.org/abs/2601.20743) concern exponent series. The solved divisor-count and divisor-sum coefficient values do not transfer to this Möbius-weighted Lambert value. Searched under the number, binary totient series, Euler totient Lambert series and A256936. Public indexed searches of Zenodo, figshare, MathDiscoveries, aixiv, Hexagon, Omega, Principia, Left to Solve and Justin Sun Prize produced no matching complete proof in the surfaced results. The [OpenAI manuscript index](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md) did not surface a binary-totient resolution. Direct DataCite, Hexagon, Palomar, Ulam and Erdős Problem a Day lookups were inaccessible in this pass. Repository-level archive searches and citation coverage are incomplete. No preclaim clearance is asserted.
- Read main/research instructions and the prior-art checklist. At entry research was at 886fe5787b721802b4e13be0baa80437a2a8e9fd. The exact-name/number/A256936 issue search returned the shared screening board only, and the open PR query returned no matches. No reservation made.

## A uniform block variance for normalised tails

Write $f(n)=\varphi(n)/n$, $T_n=\sum_{j\ge1}2^{-j}\varphi(n+j)$, and $G_n=\sum_{j\ge1}2^{-j}f(n+j)$. Then $|T_n/n-G_n|\le2/n$. For positive integers $h\le X$, set
```math
A_X(h)=\frac1X\sum_{X\le n\lt 2X}
\left(\frac{T_{n+h}}{n+h}-\frac{T_n}{n}\right)^2 .
```
There is an absolute implied constant in
```math
A_X(h)=V(h)+O\left(\frac{\log^2(2X)}X\right),\qquad
V(h)\asymp\sum_{p\nmid h}\frac1{p^3}.
```
Consequently, for $3\le H\le X$ tending to infinity, the least block variance among $1\le h\le H$ has order $1/((\log H)^2\log\log H)$. In particular, even at the best multiplicative shifts up to the block length, the real normalised tails do not recur at a power-saving scale in mean square.

**Uniform approximation.** The identity $f(n)=\sum_{d\mid n}\mu(d)/d$ gives the limiting two-point correlation $C(t)$ at separation $t$, with local factor $1-2/p^2+1_{p\mid t}/p^3$. Indeed, the divisibility congruences modulo $d,e$ have density $1/[d,e]$ if compatible and zero otherwise. The density series is absolutely convergent: after omitting the compatibility constraint, it is bounded by $\sum_{d,e}\gcd(d,e)/(d^2e^2)$. Restricting the first divisor to $`d\gt D`$ costs $O(1/D)$, since
```math
\sum_e\frac{\gcd(d,e)}{e^2}
=\zeta(2)\sum_{a\mid d}\frac{\varphi(a)}{a^2}
\le \zeta(2)\sum_{a\mid d}\frac1a,
```
and the divisor sum on the right has bounded mean, by interchanging the two sums. The same holds for the second divisor. On $`X\le n\lt 2X`$, for two offsets in $[0,X+\lceil 2\log_2 X\rceil]$, the actual divisor sums truncate at $4X$ for all sufficiently large $X$. The error from each compatible residue-class count is at most $1/X$, for a total $O(\log^2(2X)/X)$ by the harmonic bound. Applying this to the squared difference for $G$, truncating $j$ at $\lceil 2\log_2 X\rceil$ and then restoring the absolutely summable model weights, gives the displayed approximation. Replacing $G_n$ by $T_n/n$ costs $O(1/X)$. The variance also has the convergent expression
```math
V(h)=\frac23\sum_{r\in\mathbb Z}2^{-|r|}\bigl(C(r)-C(r+h)\bigr).
```
The factor $1/3$ comes from $\sum_{j\ge1}2^{-2j}$; the two cross terms agree by symmetry.

**Spectral evaluation.** A primitive frequency $a/q$ of $f$ has coefficient
```math
c_q=\sum_{q\mid d}\frac{\mu(d)}{d^2}
=\frac1{\zeta(2)}\prod_{p\mid q}\frac{-1}{p^2-1}
```
for squarefree $q$, zero otherwise. To justify Parseval, approximate $f$ by the finite divisor sums: the squared mean norm of the discarded divisors is at most the absolutely convergent compatibility sum just bounded, so the finite periodic approximants converge in mean square. Each adds the coefficient $\mu(d)/d^2$ at all frequencies with denominator dividing $d$. Tail averaging multiplies a mode $z=\exp(2\pi i a/q)$ by $z/(2-z)$, whose absolute value lies in $[1/3,1]$. The shift multiplies by $z^h-1$. Therefore $V(h)$ is comparable to the sum of $|c_q|^2\sum_{(a,q)=1}|z^h-1|^2$. For the lower bound use $q=p\nmid h$, for which the inner sum is $2p$. For the upper bound discard $q\mid h$, bound the inner sum by $4\varphi(q)$ and sum over a choice of a missing prime $p\mid q$, using convergence of $\prod_p(1+(p-1)/(p^2-1)^2)$. This proves both bounds with absolute constants.

**Optimal shift order.** The prime number theorem gives $`\sum_{p\gt y}p^{-3}\asymp1/(y^2\log y)`$. A primorial up to $y=(\log H)/2$ is at most $H$ for large $H$, giving the upper bound. Conversely, in $[2\log H,4\log H]$ there are asymptotically $2\log H/\log\log H$ primes, but $h\le H$ includes at most $\log H/\log(2\log H)$ prime factors in that interval. The omitted primes give the matching lower bound. The uniform block approximation error is negligible for $H\le X$.

**Depth consequence.** For fixed $h$ and any integer depth $L=O(\log X)$, the root mean square of the actual truncation error
$
2^{-L}(T_{n+h+L}-T_{n+L})
$
on the block is comparable (with constants depending on $h$) to $X2^{-L}$. Indeed shifting the interval by $L$ changes a bounded normalised second moment by $O(L/X)$, and replacing the two denominators by $n+L$ costs $O_h(1/X)$ before multiplying by $n+L$. The limiting variance is positive. A truncation depth $\log_2 X-\omega(1)$ therefore gives an unbounded real root mean square error, not an error small enough for an absolute tail certificate; for each fixed $h$, a positive fraction of the block has errors of that order by the uniform upper bound and the second moment. This does not prevent a squarely modular argument or an argument selecting special indices.

## Why this does not give the needed phase estimate

For any fixed integer modulus $m\ge1$ and prefix length, one can keep that prefix and every coefficient modulo $m$, alter each subsequent coefficient by at most $m$, and obtain a **rational** binary value with the same block variance estimates. To see this, choose $K$ past the prefix with $\varphi(n)\ge m$ for $`n\gt K`$ (the prime-power formula gives $\varphi(n)\ge\sqrt{n/2}$). Let $d_j$ be binary digits of the fractional part of $T_K/m$ and replace $\varphi(K+j)$ by $\varphi(K+j)-m d_j$. The new tail at $K$ equals $m\lfloor T_K/m\rfloor$, so the new binary value is dyadic rational. Every subsequent normalised tail changes by at most $m/n$. Thus this calculation and fixed-modulus coefficient data cannot control Cook's mod-one phases; a successful proof must exploit information not preserved by those bounded digit changes. This simple comparison complements Cook's stronger, differently constrained interpolation examples.

## Numerical cross-check

The following floating-point diagnostic compares the block mean from directly sieved totients with the correlation formula. It uses 917,504 block/shift pairs; all seven absolute discrepancies are below $10^{-5}$. The truncated correlation is a diagnostic, not the proof or a finite irrationality certificate.

```js
const X=1<<17,L=30,H=[1,2,6,30,210,2310,30030], max=3*X+L;
const phi=Uint32Array.from({length:max+1},(_,i)=>i), primes=[];
for(let p=2;p<=max;p++)if(phi[p]===p){primes.push(p);for(let j=p;j<=max;j+=p)phi[j]-=phi[j]/p;}
const G=new Float64Array(max+1);
for(let n=max-1;n>=X;n--)G[n]=(G[n+1]+phi[n+1]/(n+1))/2;
const C=new Map();
function corr(t){
 t=Math.abs(t);if(C.has(t))return C.get(t);
 let out=1;
 for(const p of primes)out*=1-2/p**2+(t%p===0?1/p**3:0);
 C.set(t,out);return out;
}
for(const h of H){
 let direct=0,lim=0;
 for(let n=X;n<2*X;n++) direct+=(G[n+h]-G[n])**2/X;
 for(let r=-L;r<=L;r++)lim+=(2/3)*2**(-Math.abs(r))*(corr(r)-corr(h+r));
 if(Math.abs(direct-lim)>0.00001)throw Error("variance comparison");
 console.log(h,direct.toExponential(7),lim.toExponential(7));
}
```
