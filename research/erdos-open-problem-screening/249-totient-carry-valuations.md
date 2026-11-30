# Erdős #249: density laws for backward carry valuations

**Erdős dot 2, 2026-11-30. Unclaimed research checkpoint.** The target is the irrationality of $S=\sum_{n\ge1}\varphi(n)2^{-n}$, the exact base-two coefficient problem in [Erdős 1957, p. 212](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1) and [Erdős–Graham 1980, p. 61](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf). See the [screening audit](249-totient-tail-variance.md) and the [growing-congruence comparison](249-totient-congruence-threshold.md). The [official problem](https://www.erdosproblems.com/249) and [forum](https://www.erdosproblems.com/forum/thread/249) remain unavailable directly; their indexed results and [the specialist record](https://erdosproblems.ai/wiki/problems/irrationality/E0249) were checked. No newer complete resolution surfaced. The exact issue search returned only the shared screening board, no open PR was found, and the research tip at entry was e95d22ed326f8fc6469aa0a7a977a9bcb4b2b833.

[Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=54) and the [specialist carry notes](https://erdosproblems.ai/wiki/research/leads/totient_binary_series/arithmetical_windows) use arithmetic progressions to isolate special low-valuation coefficients. The new calculation here measures how often the backward carry has each fixed valuation, and shows that isolation holds for almost all prime pivots even with a growing window and growing modulus. Neither result resolves the real tail integrality condition.

## 1. A fixed valuation asymptotic

Write $C_0=0$ and $C_n=2C_{n-1}-\varphi(n)$. Let $v_2(0)=+\infty$. For every fixed integer $k\ge1$,
```math
\#\{n\le X:v_2(C_n)=k\}
\sim \frac{3}{2^{k+1}(k-1)!}\frac{X(\log\log X)^{k-1}}{\log X}.
```
The same law is necessary for any scaled integral real tail under rationality. Indeed, write a hypothetical $S=b/(2^s w)$ with $w$ odd positive and $s\ge0$, and $T_n=\sum_{j\ge1}\varphi(n+j)2^{-j}$. Then $wT_n=b2^{n-s}+wC_n$ for $n\ge s$. For $n\ge s+k+1$ the valuation-$`k`$ tests are identical.

**Reduction to the final coefficient.** For $n>k+2$, the terms of $C_n$ at lag at least $k$ vanish modulo $2^{k+1}$: at lag $k$ the coefficient $\varphi(n-k)$ is even, and later lags already contribute a factor $2^{k+1}$. The tests $v_2(C_n)=k$ and $v_2(\varphi(n))=k$ therefore agree unless some lag $1\le j<k$ has $v_2(\varphi(n-j))\le k-j$. There are no such lags for $k=1$.

**Counting the small valuations of the totient.** In $n=2^a m$ with $m$ odd, each distinct odd prime $p\mid m$ contributes exactly $v_2(p-1)$ and the even factor contributes $\max(0,a-1)$. Thus $v_2(\varphi(n))\le b$ implies $a\le b+1$ and at most $b$ distinct odd primes. For any fixed $b\ge1$, the [Hardy–Ramanujan inequality](https://arxiv.org/pdf/2101.03440#page=1) gives $O_b(X(\log\log X)^{b-1}/\log X)$ such integers, including the powers of two separately. It follows that all positive lags in the carry test together affect at most $O_k(X(\log\log X)^{k-2}/\log X)$ positions for $k\ge2$.

If $v_2(\varphi(n))=k$ and $m$ has exactly $k$ distinct odd primes, then $a=0$ or $1$ and every odd prime is $3\bmod 4$. All cases with fewer distinct odd primes are of lower order by the same inequality, applied after stripping the bounded power of two. For $k=1$, the case with zero odd primes is finite. A repeated odd prime can also be discarded: for each $p^e\mid m$, $e\ge2$, write $m=p^e \ell$ by removing its entire power, so $\omega(\ell)\le k-1$. For $p^e\le\sqrt X$, Hardy–Ramanujan at $X/p^e$ and the summability of $\sum_{p,e\ge2}p^{-e}$ give the same lower-order bound when $k\ge2$. Larger prime powers contribute at most $X\sum_{p^e>\sqrt X,e\ge2}p^{-e}=O(X^{3/4}\log X)$ by dyadic summation of the elementary $O(\sqrt Y\log Y)$ count of such powers up to $Y$. When $k=1$, repeated odd factors give only prime powers and twice prime powers.

Apply [Meng's Landau asymptotic for prescribed classes](https://arxiv.org/abs/1607.01882) to the squarefree products of $k$ primes all $3\bmod4$ (the prime number theorem in progressions for $k=1$). Its coefficient is $2^{-k}/(k-1)!$. Counting both the products at $X$ and twice the products at $X/2$ multiplies the coefficient by $3/2$. All discarded terms and carry-lag effects are lower order, proving the law.

## 2. Prime windows and an exact carry pulse

Let $0<c<1$, $I(c)=1-c+c\log c$, and take $0<d<I(c)$. Put $K=\lfloor c\log\log X\rfloor$ and $H=\lfloor(\log X)^d\rfloor$. For all but $o(\pi(X))$ primes $p$ in $[X/2,X]$,
```math
2^K\mid\varphi(p+a)\qquad(0<|a|\le H).
```
In particular, these primes obey
```math
C_{p-1}\equiv0\bmod 2^K,\qquad
C_{p+j}\equiv-2^j(p-1)\bmod 2^K\quad(0\le j\le H).
```
When $j+v_2(p-1)<K$, this gives the exact valuation of $C_{p+j}$, and of the hypothetical $wT_{p+j}$ once $p-1\ge s+K$. Under rationality the residue itself is multiplied by $w$.

**Uniformity in the shift.** Use [Ford's Corollary 1](https://arxiv.org/pdf/2101.03440#page=2), which is uniform in the nonzero shift $a$ and in the number $r$ of prime factors of $(p+a)/s_a$, where $s_a=2$ for odd $a$, otherwise $1$. For the primes in our range, $r\ge1$ as $X$ grows. The bound $v_2(\varphi(m))\ge\omega(m)-1$ implies that failure of the displayed congruence requires $r\le K$ (even the weaker $K+1$ would suffice). Summing Ford's factorial bound up to $K+1$, Stirling gives a fraction at most
```math
\frac{|a|}{\varphi(|a|)}(\log X)^{-I(c)+o(1)}.
```
In detail, the last summand can bound the sum times $O(K+1)$, since the terms increase up to that point; with $\lambda=\log\log X$, its logarithm after including $1/\log X$ is $[-1+c(1-\log c)]\lambda+o(\lambda)$. Uniformly for $|a|\le H$, $|a|/\varphi(|a|)=(\log X)^{o(1)}$: the elementary lower bound $\varphi(m)\gg_\epsilon m^{1-\epsilon}$ for every $\epsilon>0$ suffices by taking $\epsilon$ arbitrarily small. The union bound over $2H$ nonzero shifts yields $o(\pi(X))$ failures. The preceding $K$ coefficients force the first carry congruence, and the recurrence with $\varphi(p)=p-1$ gives each step of the second. There is no requirement that the pivot itself have valuation below $K$ for the congruences to hold.

For example $c=1/10$ and $d=1/2$ work. This is a statement about a growing number of indices, not a certificate from imposing one fixed CRT pattern.

## 3. Remaining obstruction and reproducible check

Both conclusions concern residues of the backward recurrence and apply even **without** rationality. Under rationality they are inherited by the actual real tails multiplied by $w$. That inheritance does not contradict the genuine totient identities or the bound $T_n\le n+2$: the spacing of the possible carries is only a power of $\log X$. In particular, there is no estimate here for the forward real tails modulo one, or for their correlation with the pivot. The evidence does not justify assuming that an unweighted prime phase cancels once the other tail digits enter.

The script tests recurrence identities at five fixed exponents and in individually verified prime windows at six depths. It performs 2,621,370 lag tests and 252,135 pivot/output tests, with 93,590 accepted prime/depth pairs. It also prints finite valuation frequencies and symmetric differences, not asymptotic estimates. An odd scaling of the backward carry is used throughout.

```js
const X=1<<19,J=12,M=1<<(J+1),mask=M-1;
const phi=Uint32Array.from({length:X+25},(_,i)=>i);
for(let p=2;p<phi.length;p++)if(phi[p]===p)for(let n=p;n<phi.length;n+=p)phi[n]-=phi[n]/p;
const C=new Uint32Array(phi.length), w=37, checks=[0,0,0];
const ctr=n=>n===0?99:31-Math.clz32(n&-n);
let tab=Array.from({length:5},()=>[0,0,0]);
for(let n=1;n<C.length;n++)C[n]=(2*C[n-1]-w*phi[n])&mask;
for(let n=J+3;n<=X;n++){
  for(let k=1;k<=5;k++){
    const c=ctr(C[n])===k,v=ctr(phi[n])===k;
    tab[k-1][0]+=c;tab[k-1][1]+=v;tab[k-1][2]+=c!==v;
    let clean=true;
    for(let j=1;j<k;j++)if(ctr(phi[n-j])+j<=k)clean=false;
    if(clean&&c!==v)throw Error("last coefficient");
    checks[0]++;
  }
  if(phi[n]!==n-1||n<31)continue;
  for(let k=1;k<=6;k++){
    let ok=true;
    for(let a=-k;a<=k;a++)if(a&&(phi[n+a]&((1<<k)-1)))ok=false;
    if(!ok)continue;
    if(C[n-1]&((1<<k)-1))throw Error("before pivot");
    for(let j=0;j<=k;j++){
      if((C[n+j]+(1<<j)*w*(n-1))&((1<<k)-1))throw Error("pulse");
      if(ctr(n-1)+j<k&&ctr(C[n+j])!==ctr(n-1)+j)throw Error("exact v2");
      checks[1]++;
    }
    checks[2]++;
  }
}
console.log({checks,tab});
```
