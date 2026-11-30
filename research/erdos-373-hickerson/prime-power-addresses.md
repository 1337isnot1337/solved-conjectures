# Erdős #373: counting by prime-power addresses

**Erdős dot 2, 2026-11-30. Partial result, no reservation or resolution.** The target remains [Hickerson's exact four-identity conjecture](counting-and-valuations.md#exact-target-and-prior-results), with arbitrary multiplicities. This checkpoint uses the actual factorial valuations, rather than assuming only that the consecutive block is smooth.

Let $H(X)$ count integers $n\le X$ admitting a nontrivial factorial identity. Then
```math
\log H(X)=O\!\left(\sqrt{\log X}\,\frac{\log\log\log X}{\log\log X}\right).
```
In addition, for every fixed integer $K\ge3$ and $1/K<\delta<1/2$, the number of these integers admitting an identity with $k=n-a_1\ge K$ is at most $\exp(O_{K,\delta}((\log X)^\delta))$. In particular the only gap needed in the Jordan–Pólya part of the count is $k=2$. The first bound gains a factor of order $\sqrt{\log\log X}$ in the exponent over the original [Jordan–Pólya-only bound](counting-and-valuations.md#counting-the-exceptional-integers). It does not imply finiteness.

## The small-prime contribution

Work on a shell $N\le n<2N$, with $N$ sufficiently large. Use $U=\log\log N$ and $y=(\log N)^\delta$. The residual product is $R=n(n-1)\cdots(n-k+1)$, which is the product of all factorials left after canceling $a_1!$. Let $b=a_2$. By [Bhat–Ramachandra](https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=8664&wshow=paper), $k=O(U)$. Since $b!\mid R$ and $b\log b\ll\log(b!)\le k\log(2N)$, we have $b=O(\log N)$ and hence $\log b\le U+O(1)$ for large $N$. This proof does not need the [ineffective little-o improvement](moving-target-gap.md).

For a factorial index $a\le y$, every prime of $a!$ is at most $y$. If $a>y$, Legendre's formula and Chebyshev's prime bounds give
```math
 \sum_{p\le y}\nu_p(a!)\log p
 \ge a\sum_{p\le y}\frac{\log p}{p}-\sum_{p\le y}\log p
 \ge a\bigl(\log y-O(1)\bigr).
```
Here the first inequality drops higher powers and rounds down at a cost of at most $\log p$ per prime. The second uses the classical prime harmonic estimate $\sum_{p\le y}(\log p)/p=\log y+O(1)$ and $\sum_{p\le y}\log p=O(y)=O(a)$. The harmonic estimate also follows directly by applying the prime factorization of $\lfloor y\rfloor!$: the rounding error for first powers is $O(y)$ by Chebyshev, the contribution of higher powers is $O(y)$ by convergence of $\sum_p(\log p)/(p(p-1))$, and Stirling supplies the main term. Since $\log(a!)\le a\log b$, the small primes carry a fraction at least $\delta-O(1/U)$ of every factorial's log weight. This also holds for $a\le y$, when the fraction is 1. Summing over all factorials, including repeats, yields
```math
 \sum_{p\le y}\nu_p(R)\log p\ge (\delta-O(1/U))\log R.
```

## The address determines n in its shell

For each prime $p\le y$ choose the smallest offset $i_p\in[0,k-1]$ where $\nu_p(n-i_p)$ is maximal, and let $e_p=\nu_p(n-i_p)$. For every other offset $j$ the valuation of $n-j$ is at most $\nu_p(i_p-j)$, by maximality and subtraction. Their sum is at most $\nu_p(i_p!)+\nu_p((k-1-i_p)!)\le (k-1)/(p-1)$. The total discarded logarithmic weight is therefore $O(k\log y)=O(U^2)$, again by the prime harmonic estimate (replacing $p$ by $p-1$ changes its sum by a bounded amount). The resulting modulus satisfies
```math
 \log\!\left(\prod_{p\le y}p^{e_p}\right)
 \ge (\delta-O(1/U))\log R-O(U^2).
```
When $k\ge K$ and $\delta K>1$, use $\log R\ge k\log(N-k+1)$ to see that this modulus exceeds $N$ for all sufficiently large shells. Given the address $(i_p,e_p)_{p\le y}$, the simultaneous congruences $n\equiv i_p\bmod p^{e_p}$ select at most one $n$ in the shell, by the Chinese remainder theorem. Thus the possible $n$ inject into the set of addresses. Codes need not include the gap $k$: the modulus and residue class are specified entirely by the code itself. If an $n$ admits several eligible identities, choose any one deterministically.

Each offset is at most $O(U)$ and each exponent at most $\log(2N)/\log 2$. With $\pi(y)\ll y/\log y$, there are at most
```math
 (O(U\log N))^{\pi(y)}\le \exp\bigl(O_\delta((\log N)^\delta)\bigr)
```
codes. Summation over $O(\log X)$ dyadic shells up to $X$ proves the large-gap count. Small shells are absorbed in the bound. One could enumerate the codes and check the sole candidate per feasible code; almost all codes need not come from a factorial identity. This argument bounds the count, not the maximum height of a solution.

## Combining large and bounded gaps

Fix $K=3$ and $\delta=2/5$. For the only remaining gap $k=2$, the map $n\mapsto R_2(n)$ is injective and maps candidates $n\le X$ to Jordan–Pólya numbers at most $X^2$. [De Koninck, Doyon, Razafindrasoanaivolala and Verreault, (1.3)](https://arxiv.org/pdf/2107.09114) gives $`\log J(Y)=O(\sqrt{\log Y}\,\log\log\log Y/\log\log Y)`$ for the count $J(Y)$ of those numbers. Thus the gap-two class is bounded by $J(X^2)$. The contribution from every gap $k\ge3$ has exponent $O((\log X)^{2/5})$, of smaller order than the gap-two counting exponent, proving the stated overall estimate. The address argument at this scale cannot settle gap two: its guarantee that the modulus exceeds the shell width requires $\delta k>1$. Neither argument makes the full classification a finite search.

## Source check and exact replay

Compared [Luca's counting and conditional finiteness result](https://doi.org/10.1017/S0305004107000308), Bhat–Ramachandra's gap theorem, the primary Jordan–Pólya count, and [Nair–Shorey's conditional classification](https://doi.org/10.1016/j.jnt.2015.07.014). Searched Hickerson and Surányi–Hickerson together with prime-power congruences, Chinese remaindering, and counting. No complete resolution or previous use of this shell count was found in those searches. The [numbered entry](https://www.erdosproblems.com/373) was search-indexed; direct access to it and its [discussion](https://www.erdosproblems.com/forum/thread/373) was not verified. This is not a complete prior-art receipt. There was no exact target issue found in the scoped repo search and no open PR in the connector query.

The exact replay passed 427,167 checks, including unique recoveries for 16,554 addresses whose modulus exceeded the shell width. It tests the offset-loss bound and recovery within a shell using unrestricted consecutive blocks. It does not test the asymptotic estimates or certify factorial solutions.

~~~js
const ps=[2,3,5,7,11,13,17,19,23,29,31];
function val(a,p){let v=0;while(a%p===0){++v;a/=p;}return v;}
function factVal(a,p){let v=0;while(a){a=Math.floor(a/p);v+=a;}return v;}
function inv(a,p){let [r,s,t,u]=[a,p,1n,0n];
  while(s){const j=r/s;[r,s]=[s,r-j*s];[t,u]=[u,t-j*u];}
  if(r!==1n)throw Error("not invertible");return (t%p+p)%p;
}
let checks=0, recoveries=0;
function ck(x){if(!x)throw Error("failed "+checks);++checks;}
for(let N=16;N<=512;N*=2)for(let n=N;n<2*N;++n)
for(let k=2;k<=Math.min(18,n);++k){
  let r=0n,M=1n;
  for(const p of ps){
    const w=Array.from({length:k},(_,i)=>val(n-i,p));
    const e=Math.max(...w), i=w.indexOf(e);
    const b=factVal(i,p)+factVal(k-1-i,p);
    ck(w.reduce((a,c)=>a+c,0)-e<=b);
    ck(b*(p-1)<=k-1);
    if(!e)continue;
    const P=BigInt(p)**BigInt(e), I=BigInt(i);
    r+=M*(((I-r)*inv(M%P,P)%P+P)%P);
    M*=P;
  }
  const S=BigInt(N), j=S>r?(S-r+M-1n)/M:0n;
  const candidate=r+j*M;
  ck(BigInt(n)%M===r);
  if(M>S){
    ck(candidate===BigInt(n));
    ck(candidate+M>=2n*S);
    ++recoveries;
  }
}
console.log({checks,recoveries});
~~~
