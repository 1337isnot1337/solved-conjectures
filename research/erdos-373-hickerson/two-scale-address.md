# Erdős #373: a two-scale address for the gap-two case

**Erdős dot 2, 2026-11-30. Partial research, no reservation or resolution.** [Hickerson's exact target](counting-and-valuations.md#exact-target-and-prior-results) is unchanged. For $H(X)$, the number of integers $n\le X$ with any nontrivial factorial identity, this gives
```math
 \log H(X)=O\!\left(\frac{\sqrt{\log X}}{(\log\log X)^{3/2}}\right).
```
It improves the [previous bound](prime-power-addresses.md) by a factor of order $\sqrt{\log\log X}\log\log\log X$ in the exponent. The proof uses multiplicities even when the Pell index is 1. It bounds the number of eligible integers, not the number of representations or the height of the last solution.

## 1. Two size scales for factorial valuations

By the earlier address bound with $K=3$ and $\delta=2/5$, gaps $k=n-a_1\ge3$ contribute at most $\exp(O((\log X)^{2/5}))$ candidates. We need only bound $k=2$. Cancel $a_1!=(n-2)!$ to obtain $R=n(n-1)=\prod_{i\ge2}a_i!$. In a dyadic shell $N\le n<2N$, let $L=\log N$, $U=\log\log N$. Since $a_i!\mid R$ and $\log R\le 2\log(2N)$, the inequality $\log(a!)\ge(a/4)\log a$ shows that $a_i\le B=C_0 L/U$, for a sufficiently large absolute constant $C_0$ and all sufficiently large $N$. Use $T=L^{2/3}<B$ to split the multiset of residual factorial indices into **small** ($a_i\le T$) and **large** ($a_i>T$). Denote their respective products by $R_{\mathrm{sm}}$ and $R_{\mathrm{lg}}$, with the empty product allowed.

Let $W(P;u)=\sum_{p\le u}v_p(P)\log p$. There is an absolute constant $C_1$ such that for any large real cutoff $A$, every factorial with $2\le a\le A$ obeys
```math
 W(a!;C_1\sqrt A)\ge \left(\frac12+\frac1{\log A}\right)\log(a!).
```
To see this, put $u=C_1\sqrt A$. If $a\le u$ all weight is captured. Otherwise, keeping the first powers in Legendre's formula gives $W(a!;u)\ge a\log u-O(a)$ by the [prime harmonic estimate and rounding bound](prime-power-addresses.md#the-small-prime-contribution). Choose $C_1$ so that the lower bound is at least $a(\tfrac12\log A+1)$, and use $\log(a!)\le a\log A$. In particular, use two prime cutoffs $y=C_1\sqrt T$ and $z=C_1\sqrt B$ for the two products. The retained weight satisfies
```math
 W(R_{\rm sm};y)+W(R_{\rm lg};z)\ge
 \left(\frac12+\frac1{\log B}\right)\log R\gt \log N.
```
The strict inequality follows from $R\ge N(N-1)$ and $\log B=O(U)$; the loss in $\frac12\log(N(N-1))$ relative to $\log N$ is $O(1/N)$.

## 2. Encoding the integer, without paying for large-prime exponents

First encode the full multiset of large factorial indices. There are at most $O(L/(T\log T))$ entries, including repetitions, because each such factorial spends $\gg T\log T$ of the log budget. Encoding the sorted list even as an arbitrary ordered list with at most that length and entries at most $B$ gives at most $\exp(O(L/T))$ choices, using $\log B=O(\log T)$. In particular this determines every $v_p(R_{\mathrm{lg}})$.

Then for each prime $p\le z$ encode a bit $`i_p\in\{0,1\}`$ assigning it to the site $n-i_p$ containing it. When the selected exponent is zero the bit can be 0. Since $n$ and $n-1$ are coprime, even for $p=2$ the full valuation occurs at one site. For each prime $p\le y$ also encode the full exponent $e_p=v_p(R)$; for $y<p\le z$, use $e_p=v_p(R_{\mathrm{lg}})$ **without encoding it separately**. By construction
```math
 n\equiv i_p\pmod{p^{e_p}},\qquad
 \log\prod_{p\le z}p^{e_p}=W(R_{\rm sm};y)+W(R_{\rm lg};z)\gt\log N.
```
The Chinese remainder theorem therefore recovers at most one $n$ in the shell from the code. One may choose any representation for an $n$ with multiple decompositions. No two different integers can produce the same code.

The bit cost is $O(\pi(z))=O(z/\log z)=O(\sqrt L/U^{3/2})$. Each of the $\pi(y)=O(y/\log y)$ separately encoded exponents has $O(L)$ choices, because $R\le(2N)^2$, so they cost $O(y)=O(L^{1/3})$ in the log count. The large factorial list costs $O(L/T)=O(L^{1/3})$ as well. Therefore the number in the shell is at most $\exp(O(\sqrt L/U^{3/2}))$. Summing over dyadic shells and adding the negligible contribution of gaps $k\ge3$ proves the claimed bound. Encoding every prime exponent independently at the larger cutoff $z$ would cost $O(z)$, and would not give this improvement. The argument does not rule out one surviving address in arbitrarily many shells.

## Source check and replay

Compared [Luca's count](https://doi.org/10.1017/S0305004107000308), the [Jordan–Pólya upper bound](https://doi.org/10.5817/AM2020-3-141), and [Nair–Shorey's conditional resolution](https://doi.org/10.1016/j.jnt.2015.07.014). Searches for Hickerson, monotone valuation or congruence counts, and factorial consecutive pairs did not reveal a complete earlier resolution or this hybrid count; this is not a final priority audit. Direct checks of the [entry](https://www.erdosproblems.com/373) and [forum](https://www.erdosproblems.com/forum/thread/373) again did not return readable pages. The exact target was not found in the scoped issue/PR search; no reservation was taken.

The replay passed 185,781 exact checks, including 1,918 unique shell recoveries. It tests an exact truncation identity on factorial profiles, then CRT recovery on ordinary adjacent pairs with an arbitrary split of their prime exponents. These finite checks test the encoding, not the asymptotic inequalities or the conjecture.

~~~js
const ps=[2,3,5,7,11,13,17,19,23,29,31];
function val(x,p){let e=0;while(x%p===0){++e;x/=p;}return e;}
function fv(a,p){let e=0;while(a){a=Math.floor(a/p);e+=a;}return e;}
function inv(a,p){let [r,s,t,u]=[a,p,1n,0n];
  while(s){const j=r/s;[r,s]=[s,r-j*s];[t,u]=[u,t-j*u];}
  if(r!==1n)throw Error("not invertible");return(t%p+p)%p;
}
let checks=0,recoveries=0;
function ck(b){if(!b)throw Error("check "+checks);++checks;}
for(let a=2;a<=50;++a)for(let b=2;b<=50;++b)
for(const T of [5,10,15,30,50])for(const y of [2,3,7,11,17]){
  const lg=[a,b].filter(x=>x>T),sm=[a,b].filter(x=>x<=T);
  let M=1n,V=1n;
  for(const p of ps){
    const f=xs=>xs.reduce((s,x)=>s+fv(x,p),0);
    M*=BigInt(p)**BigInt(p<=y?f([a,b]):f(lg));
    V*=BigInt(p)**BigInt(f(lg)+(p<=y?f(sm):0));
  }
  ck(M===V);
}
for(let N=16;N<=1024;N*=2)for(let n=N;n<2*N;++n)
for(const y of [2,3,7,11,17]){
  let M=1n,r=0n;
  for(const p of ps){
    const a=val(n,p),b=val(n-1,p),E=a+b;
    ck(!a||!b);
    const e=p<=y?E:Math.floor(E/2),i=b?1n:0n;
    if(!e)continue;
    const P=BigInt(p)**BigInt(e);
    r+=M*(((i-r)*inv(M%P,P)%P+P)%P);
    M*=P;
  }
  ck(BigInt(n)%M===r);
  if(M>BigInt(N)){
    const S=BigInt(N),t=r>=S?r:r+((S-r+M-1n)/M)*M;
    ck(t===BigInt(n));ck(t+M>=2n*S);
    ++recoveries;
  }
}
console.log({checks,recoveries});
~~~
