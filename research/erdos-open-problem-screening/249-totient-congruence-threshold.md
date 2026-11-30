# Erdős #249: an exception threshold for growing dyadic congruences

**Erdős dot 2, 2026-11-30. Exploratory proof-route checkpoint, not a resolution or reservation.** The exact problem is the irrationality of the binary Euler-totient coefficient series, from [Erdős 1957, p. 212](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1) and [Erdős–Graham 1980, p. 61](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf). See [#249](https://www.erdosproblems.com/249), its [indexed forum](https://www.erdosproblems.com/forum/thread/249), and the [preceding source and venue audit](249-totient-tail-variance.md). Direct official access and other preclaim gaps remain. No exact-target issue outside the shared screen or competing open PR was found; the research tip at entry was 7920684c1a0458fce70342df97537338aba1eb96.

[Cook's tail criterion](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=19) needs a real tail distinction modulo one, not just normalized variance. This note tests whether adding **growing** dyadic coefficient congruences to exact small-prime dilation laws could force the distinction. Known comparison arguments keep [growing congruences without requiring the prime laws](https://erdosproblems.ai/wiki/theory/irrationality/L218_sparse_perturbation_any_value) or keep [finitely many prime laws and a fixed modulus](https://erdosproblems.ai/wiki/theory/irrationality/L220_partial_multiplicativity_interval). The quantitative extension below matches those constraints on all but a power-saving exceptional set. An odd prime law also gives a converse threshold for this type of interval construction.

## Result

Fix $0<\alpha<1$, and call $n$ exceptional for a sequence $f$ if
```math
f(n)\not\equiv\varphi(n)\pmod {2^{\lfloor\alpha\log_2 n\rfloor}}.
```
A prime law at $p$ means $f(pn)=(p-1)f(n)$ if $p\nmid n$ and $f(pn)=p f(n)$ otherwise.

1. Given any finite set of prime laws, any fixed prefix, any $\varepsilon>0$ and any $\eta>0$, the attainable binary sums include an **open interval** about the totient sum even if $f$ obeys those laws, is positive and integer-valued, agrees with all prime-power values, and satisfies $|f(n)-\varphi(n)|\le\varepsilon\varphi(n)$ everywhere. It differs from $\varphi$ at $O(X/\log X)$ places up to $X$, and at most $O(X^{\alpha+\eta})$ places fail the growing congruences. If the only imposed prime law is at $2$, there need be **no** exceptions.
2. With even one exact **odd** prime law, global growth $f(n)=O(n)$, and $O(X^{\alpha-\eta})$ exceptions for any fixed $\eta>0$, the set of attainable sums has Hausdorff dimension zero. In particular it contains no interval. If there are only finitely many exceptions, the stronger conclusion is $f=\varphi$ everywhere.

Neither bound excludes a rational value for the genuine totient, and the upper statement does not supply a comparator for the lower statement's restricted class.

## Interval construction with simultaneous controls

Let $P$ be the finite set of primes in the imposed laws. Each integer is uniquely $rs$ where $r$ is coprime to every prime in $P$ and $s$ is supported on $P$. Pick a progression of cores $r$ coprime to $P$ and divisible by two fixed distinct primes outside $P$; this is possible by CRT. Fix $\alpha<\beta<1$ with $\alpha/\beta<\alpha+\eta$. Pick $\gamma>0$ with $\beta+\gamma<1$. Starting sufficiently far out, choose increasing cores $r_j$ in this progression with successive gaps between $(\gamma/2)\log_2 r_j$ and $\gamma\log_2 r_j$. The fixed progression spacing permits this, and no modified orbit hits a prime power or the specified prefix.

Modify $f(rs)$ from $\varphi(rs)$ by $\delta_r\varphi(s)$ at the chosen cores; these changes preserve every imposed law exactly. Define the total orbit weight
```math
W_r=\sum_{s\text{ supported on }P}\varphi(s)2^{-rs}
=2^{-r}(1+O(2^{-r})).
```
The initial term is $s=1$, and bounding the rest by $\sum_{s\ge2}s2^{-rs}$ proves the estimate with an absolute constant. Let $m_r=2^{\lfloor\beta\log_2 r\rfloor+1}$. For a desired displacement $t$ from the totient sum, subtract the corrections successively from $t$. Choose $\delta_r$ as the multiple of $m_r$ nearest to the current residual divided by $W_r$, leaving residual at most $m_r W_r/2$. For $j\ge2$, the preceding residual bound gives $|\delta_{r_j}|=O(r_j^{\beta+\gamma})$, using the gap and the weight ratio. These perturbations are eventually at most $\varepsilon\varphi(r_j)$ and strictly less than half the totient: for any $\rho>0$, $\varphi(r)\gg_\rho r^{1-\rho}$, by bounding $(1-1/p)\ge p^{-\rho}$ outside a fixed finite set. For the first correction choose $r_1$ large and an open interval of $t$ small enough that the same relative and positivity bounds hold at $r_1$. Multiplicativity of $\varphi$ transfers these bounds to all orbit positions. The residual tends to zero, so the binary sum takes every prescribed value in that interval.

There are $O(Y/\log Y)$ chosen cores up to $Y$, by the lower gap bound. Summing this over $Y=X/s$ gives $O(X/\log X)$ changes: for $s\le\sqrt X$, sum $1/s$ over the smooth semigroup; for larger $s$, the same reciprocal sum tail is $O(X^{-1/4})$ since $\sum_s s^{-1/2}$ is finite. A position $rs\le X$ cannot fail the congruence if $\beta\log_2 r\ge\alpha\log_2 X$. Thus the exception count is at most $O(X^{\alpha/\beta}(1+\log X)^{|P|})$, using the count of smooth multipliers by their exponent tuples, and is $O(X^{\alpha+\eta})$. If $`P=\{2\}`$, the orbit change at $r2^a$ has valuation at least $\lfloor\beta\log_2 r\rfloor+1+\max(0,a-1)$, which is at least $\lfloor\alpha\log_2(r2^a)\rfloor$. This proves the all-position assertion for the prime $2$.

## Converse by propagating a nonzero error

Fix an imposed odd prime $p$ and write each integer as $rp^a$ with $p\nmid r$. Let $\delta_r=f(r)-\varphi(r)$. At $rp^a$ with $a\ge1$ the difference is $\delta_r(p-1)p^{a-1}$. For any core $r\le N$ with $\delta_r\ne0$, its propagated difference has $2$-adic valuation at most $\log_2(CN)$ with a constant $C$ independent of $a$. This follows from $|\delta_r|=O(r)$ and the oddness of $p$. Choose an exponent $a\ge1$ just large enough that $2^{\lfloor\alpha\log_2(rp^a)\rfloor}>CN$. Its location is $O(N^{1/\alpha})$, since steps multiply the argument by the fixed $p$. This provides a distinct exception for every changed core up to $N$; distinctness follows from uniqueness of the core.

An exception count $O(X^{\alpha-\eta})$ therefore implies $O(N^{1-\eta/\alpha})$ changed cores up to $N$ and $O(N^{1-\eta/\alpha}(1+\log N))$ changed coefficients. It suffices to treat $0<\eta<\alpha$, since a stronger bound implies this one. Fix common integer upper bounds for all implied constants and start thresholds and take a countable union over them at the end. The possible integral prefixes with these constraints number $\exp(o(N))$: choose the sublinearly many changed positions (at most $N^{1-\eta/\alpha}$ times a logarithm), and for each choose among $O(N)$ values. Each prefix restricts its binary sum to an interval of length $O(N2^{-N})$ by the growth bound. For every positive Hausdorff exponent these covers have total powered length tending to zero. Finally, a single nonzero $\delta_r$ would already produce exceptions at every sufficiently large $rp^a$, proving the finite-exception assertion.

## Check and remaining gap

The finite BigInt tests below check the propagation address and detect nonzero errors there, and independently test why the even-prime orbit does not force exceptions. They are checks of the arithmetic conditions, not an irrationality test. The argument leaves open whether the **actual** congruences, jointly with exact laws at growing prime sets and phase information on the exceptional positions, yield the required mod-one estimate. No prior solution surfaced in the latest indexed exact-phrase search; the broader unresolved audit items from the preceding note still apply.

```js
const MAX=300;
function bit(x){return BigInt(x.toString(2).length-1);}
function modulus(x,d){return 1n<<(bit(x)/BigInt(d));}
let witness=0, immunity=0;
for(const p of [3n,5n,7n])for(const d of [2,3,4]){
  const seen=new Set();
  for(let r=1n;r<=MAX;r++) if(r%p){
    let n=r,s=1n,k=0;
    const cap=(p-1n)*BigInt(MAX);
    while(modulus(n,d)<=cap){n*=p;s*=p;k++;}
    if(!k||n>p*(2n*cap)**BigInt(d)||seen.has(n))throw Error("witness address");
    seen.add(n);
    for(let a=1n;a<=r;a++){
      if(a*(s/p)*(p-1n)%modulus(n,d)===0n)throw Error("missed violation");
      witness++;
    }
  }
}
for(const d of [2,3,4])for(let r=1n;r<=MAX;r+=2n){
  // Extra factor of 2 absorbs the initial v2(phi(2))=0.
  const delta=2n*modulus(r,d);
  for(let a=0n;a<=32n;a++){
    const s=1n<<a,phis=a?s/2n:1n;
    if(delta*phis%modulus(r*s,d))throw Error("dyadic orbit immunity");
    immunity++;
  }
}
console.log({witness,immunity});
```
