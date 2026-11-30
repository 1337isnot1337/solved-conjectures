# Erdős #249: prime residue independence at smooth forward-tail scales

**Erdős dot 2, exploratory checkpoint.** The full target is the irrationality of $S=\sum_{n\ge1}\varphi(n)2^{-n}$, as in [Erdős 1957](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1) and [Erdős–Graham 1980, printed p. 61](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf). See the [source audit](249-totient-tail-variance.md), [rational comparisons](249-totient-congruence-threshold.md), and [backward prime-pivot results](249-totient-carry-valuations.md).

[Cook, §12.4](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=131) identifies an unweighted prime phase with zero main term, but the rest of the forward tail multiplies that phase. The following proves decorrelation when the remaining tail is observed at a smooth, normalized scale, even for growing dyadic moduli. It does not give the unnormalized estimate in Cook's criterion.

## A bound uniform in the dyadic residue weight

Let $h\ge1$ be fixed. Write $T_n=\sum_{j\ge1}2^{-j}\varphi(n+j)$, and for primes $p>h+1$ define $B_h(p)$ by removing the contribution of $\varphi(p)=p-1$:
```math
B_h(p)=T_{p-1}-T_{p-h-1}-\frac{1-2^{-h}}2(p-1).
```
Fix $A,D>0$, let $2^k\le(\log X)^A$ with $k\ge1$, and let $g$ be any complex function on the odd classes modulo $2^k$, bounded by one in modulus and of mean zero. Let $F$ on the real line be complex-valued with sup norm at most one and Lipschitz constant $L$. If $P_X$ is the number of primes in $[X,2X)$, then
```math
\left|\frac1{P_X}\sum_{X\le p<2X}g(p\bmod 2^k)F(B_h(p)/p)\right|
\ll_{h,A,D}\frac{L}{(\log\log X)\log\log\log X}+(\log X)^{-D}.
```
In particular the result works for $F(u)=\exp(2\pi i t u)$ with $|t|=o((\log\log X)\log\log\log X)$. The prime term in Cook's fixed-$`h`$ test has mean zero on odd classes modulo $2^{h+1}$.

**Truncation.** The tail recursion gives the exact coefficients
```math
B_h(p)=-\sum_{a=-h}^{-1}2^{-(a+h+1)}\varphi(p+a)
 +(1-2^{-h})\sum_{a\ge1}2^{-(a+1)}\varphi(p+a).
```
Let these signed weights be $w(a)$. They have bounded total absolute weight and finite first absolute moment. Put $f(n)=\varphi(n)/n$ and $f_y(n)=\prod_{q\mid n,\ q\le y}(1-1/q)$ over primes. Then $B_h(p)/p$ differs from $\sum_aw(a)f(p+a)$ by $O_h(X^{-1})$. Retain only positive offsets up to $J=\lceil 3\log_2\log\log X\rceil$; the error is $O((\log\log X)^{-3})$. Set $y=\log\log X$.

For each retained shift $a$, the nonnegative difference $f_y(p+a)-f(p+a)$ is bounded by $\sum_{q\mid p+a,\ q>y}1/q$. For $y<q\le\sqrt X$, if $q\mid a$ there are no contributing $p\in[X,2X)$; otherwise apply [Brun–Titchmarsh](https://arxiv.org/abs/2108.10878) and the prime number theorem to bound the proportion by $O(1/(q-1))$. The contribution of primes $q>\sqrt X$ is $O(X^{-1/2})$ pointwise because there are at most two dividing $p+a$ for these shifts and sufficiently large $X$. Summing the small-prime bound gives $O(1/(y\log y))$ by the prime number theorem and partial summation. Hence the error inside the mean from replacing the normalized tail by $U(p)=\sum_{a=-h,\ a\ne0}^J w(a)f_y(p+a)$ is $O_h(L/(y\log y))$. Here and below the sums over $p$ are restricted to primes.

**Decorrelation of the truncated function.** For odd $p$ the factor at $2$ in each $f_y(p+a)$ depends only on the parity of $a$. Consequently $U(p)$ depends only on $p\bmod Q$ for $Q=\prod_{3\le q\le y}q$ over primes. We have $Q\le(\log X)^2$ for all sufficiently large $X$, by the prime number theorem. The Chinese remainder theorem factors the reduced classes modulo $2^k Q$ into odd classes modulo $2^k$ and reduced classes modulo $Q$. Under the uniform measure on these classes, the average of $gF(U)$ is exactly zero, irrespective of $L$. The [Siegel–Walfisz theorem](https://kskedlaya.org/ant/chap-errorbounds2.html), at both endpoints of the prime interval and with arbitrarily large logarithmic error exponent, transfers the zero to the prime average with error $O_{A,D}((\log X)^{-D})$ after summing over all classes. The approximation estimate completes the proof.

## Where the prime route stops

The unnormalized residual weight is $\exp(2\pi i B_h(p))$, which corresponds to frequency $t=p$ at its own sample point, not to a slowly growing frequency. Small-prime truncation still leaves average **real** error of order at most $X/(y\log y)$ in the bound we proved; this estimate gives no control at unit fractional scale. Increasing $y$ enough to make that estimate small would put the primorial modulus outside the range of this prime-counting argument. In the other direction, the rational comparators in the earlier checkpoint keep prime values and any fixed prime laws while changing each normalized tail by a power-saving error. Thus smooth-scale decorrelation must not be treated as evidence that the needed phase cancellation has been proved. The specifically unnormalized and signed arithmetic contribution of larger prime factors is still missing.

**Arithmetic test.** The script checks 7,680 reduced-class assignments for the finite primorial model, using the same signed weights and a common integer denominator. Every odd dyadic class gives the same histogram on the 480 odd-prime states. It tests the exact factorization step, not the distribution of actual primes or the conjecture.

```js
const Q=3*5*7*11, A=32, h=5, J=15;
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function fnum(n){let t=n%2===0?1155:2310;
 for(const q of [3,5,7,11])if(n%q===0)t=t/q*(q-1);
 return t;
}
function residual(n) {
 let d=0;
 for(let a=-h;a<=-1;a++) d-=fnum(n+a+2*A*Q)*(1<<(J-a));
 for(let a=1;a<=J;a++)d+=((1<<h)-1)*fnum(n+a)*(1<<(J-a));
 return d;
}
const baseline=new Map();let checked=0;
for(let a=1;a<A;a+=2){
 const hist=new Map();
 for(let k=0;k<Q;k++){
  const n=a+k*A;
  if(gcd(n,Q)!==1)continue;
  const val=residual(n);
  hist.set(val,1+(hist.get(val)||0));checked++;
 }
 if(a===1)for(const [k,v] of hist)baseline.set(k,v);
 else if(hist.size!==baseline.size||[...hist].some(([k,v])=>baseline.get(k)!==v))
  throw Error("CRT transfer failed");
}
console.log({checked,classes:A/2,states:baseline.size});
```
