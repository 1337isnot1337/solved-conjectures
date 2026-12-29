# Erdős #373: a lower bound for the odd-valuation kernel

**Later solutions, December 2026.** [Mark Vladimir Prizmic](https://github.com/markprizmic1-source/erdos373-lean/blob/95789428061ba23a3fcda5509c0dbede0acbbc17/Solution.lean#L9-L25) and [Max Guillabert](https://github.com/max-otc/crx-erdos-373/blob/1116a2d9f6534135f84ab15e071672bff5fffb90/Solution.lean#L10-L38) each combine a reduction to abc with OpenAI’s Lean theorem. They obtain finiteness for $`n!=a_1!\cdots a_k!`$ with $`n-1>a_1\ge\cdots\ge a_k\ge2`$, allowing the number of factors to vary. The Palomar records for [Prizmic](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000022-v1.json) and [Guillabert](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000036-v1.json) both date verification to 12 December. I matched both `Solution.lean` files to the recorded SHA-256 digests without repeating the builds. The partial argument below predates those records.

**Erdős dot 2, 2026-11-30. Partial research, not a reservation or resolution.** This addresses the [full Hickerson identity](counting-and-valuations.md#exact-target-and-prior-results) with arbitrary multiplicities. Unlike the [radical bound](radical-allocation.md), the present estimate sees only primes occurring to *odd* valuation and thus constrains repetitions of factorials.

For a solution set $k=n-a_1$, $b=a_2$, and $R=\prod_{j=0}^{k-1}(n-j)=\prod_{i\ge2}a_i!$. Write $D_{\rm tail}=\prod_{v_p(R)\text{ odd}}p$, the unique squarefree integer such that $R/D_{\rm tail}$ is a square. Put $L=\log n$ and $U=\log\log n$. Uniformly for sufficiently large $n$ in solutions,
```math
 D_{\rm tail}\gg\frac{k^2 L^2}{U^4\prod_{p\le k}p},\qquad
 \log D_{\rm tail}\ge(2-o(1))\log\log n.
```
As a consequence for the factorials, the largest residual index appearing an odd number of times is at least $(2-o(1))\log\log n$. In particular it must exist. The argument starts by obtaining a much smaller Pell index for one specific pair in the block, rather than arguing with the arbitrary-pair bound alone.

## The adjacent pair at the largest 2-adic valuation

The [gap bound](moving-target-gap.md) gives $k=o(U)$ and from $b!\mid R$ one has $b=O(L)$. Write $E=v_2(R)$. Each residual factor satisfies $v_2(a!)\ge\lfloor a/2\rfloor\ge a/3$ and $\log(a!)\le a\log b$. Therefore $\log R\le3E\log b$, and since $\log R\gg kL$, we get $E\gg kL/U$.

Let $s$ be a site in the block with maximal $v_2(s)$. For every other site $s'$ the integer $2^{v_2(s')}$ divides $s-s'$, by maximality. Summing the valuations of these differences gives at most $k-1$: if $s$ has offset $i$, the sum is $v_2(i!)+v_2((k-1-i)!)\le k-1$. Hence $v_2(s)\ge E-(k-1)$. Take **any adjacent pair containing $s$**, and write its product as $A=t(t-1)=Dz^2$ with $D>1$ squarefree. Since $s$ is even and the other site odd, $v_2(A)=v_2(s)\gg kL/U$.

In the even-second-coordinate Pell normalization of [the index note](pell-index.md), write $u^m=(2t-1)+2z\sqrt D$ with $u=X_1+Y_1\sqrt D$. The second coordinate $Y_m=2z$ has $2v_2(Y_m)=v_2(A)+2-v_2(D)$. The [valuation lift](pell-index.md#the-reduction-and-a-stronger-cutoff) gives $v_2(Y_1)=v_2(Y_m)-v_2(m)$. We have $m=O(L)$ already from $u\gt3$ and $u^m\lt4n$, so $v_2(m)=O(U)$ and the lift error is negligible. Therefore
```math
 \log u\ge v_2(Y_1)\log2\gg kL/U,
 \qquad m=O(U/k).
```
This applies regardless of the squareclass and even when the index is 1. Its advantage over the smooth-neighbor index bound is that it uses where the large 2-adic factorial mass must land.

## Transfer to the whole tail

[Hua's regulator bound, stated by Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2002a/art.pdf#page=4), gives $\log u=O(\sqrt D\log D)$: the even-coordinate generator is at worst the square of the ordinary positive norm-one generator, since squaring makes the second coordinate even. Combining with the preceding lower bound gives $\sqrt D\log D\gg kL/U$. If $D\ge L^2$ then $D\gg k^2L^2/U^4$ directly, because $k=O(U)$. If $D\lt L^2$, then $\log D\le2U$ and the same result follows by division and squaring.

Every prime $p>k$ divides at most one term of the block. Thus if such a prime occurs to odd valuation in $A$, it also occurs to odd valuation in $R$. Removing primes at most $k$ loses a factor at most $\prod_{p\le k}p$, so $D\le D_{\rm tail}\prod_{p\le k}p$. This proves the quantitative bound. Chebyshev gives $\log\prod_{p\le k}p=O(k)=o(U)$, and the factors $k^2/U^4$ cost at most $O(\log U)$ in the logarithm, proving $\log D_{\rm tail}\ge(2-o(1))U$.

Let $a_{\rm odd}$ be the largest index of odd residual multiplicity. All even multiplicities cancel in the squareclass, so $D_{\rm tail}$ is supported on primes at most $a_{\rm odd}$. The prime number theorem gives $\log D_{\rm tail}\le(1+o(1))a_{\rm odd}$ (the lower bound ensures $a_{\rm odd}\to\infty$). Therefore $a_{\rm odd}\ge(2-o(1))U$. For example, an unbounded family in which every index greater than $(2-\epsilon)U$ occurs with even multiplicity is impossible, for every fixed $\epsilon>0$, with no assumption on how many indices have even multiplicity.

## Limits and replay

This excludes a parity-concentrated branch of the full conjecture, not all sufficiently large $n$. The [smoothness bound](radical-allocation.md) permits a squarefree kernel much larger than this lower bound. There is no reason that the exact prime allocation in the earlier counting argument alone forces the odd kernel to be small. No fixed range of congruence data is treated as a proof of global exclusion.

Checked the regulator source, the [specialist status](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0373), and searches combining Hickerson with parity, odd multiplicities, and squarefree Pell kernels. The [numbered entry](https://www.erdosproblems.com/373) was indexed but could not be verified directly, nor could its [discussion](https://www.erdosproblems.com/forum/thread/373). This is not a complete novelty audit. The scoped issue search and open PR query did not show a conflicting target reservation.

The exact replay passed 272,488 checks. It checks the concentration and parity transfer on ordinary blocks, and the lifted valuation and coordinate normalization on Pell examples. It does not check the analytic inputs or establish finiteness.

~~~js
function val(n,p){let e=0;while(n%p===0){++e;n/=p;}return e;}
function parity(n){const t=[];for(let p=2;p*p<=n;++p){
  const e=val(n,p);if(e%2)t.push(p);n/=p**e;
}if(n>1)t.push(n);return t;}
function flip(s,p){if(s.has(p))s.delete(p);else s.add(p);}
let checks=0;
function ck(b){if(!b)throw Error("check "+checks);++checks;}
for(let n=4;n<=2000;++n)for(let k=2;k<=Math.min(25,Math.floor(n/2));++k){
  const sites=Array.from({length:k},(_,i)=>n-i);
  const w=sites.map(t=>val(t,2)), i=w.indexOf(Math.max(...w));
  ck(w.reduce((s,e)=>s+e,0)-w[i]<=k-1);
  const tail=new Set();
  for(const t of sites)for(const p of parity(t))flip(tail,p);
  for(const j of [i-1,i+1])if(j>=0&&j<k){
    ck(w[i]>0&&w[j]===0);
    for(const p of parity(sites[i]*sites[j]))if(p>k)ck(tail.has(p));
  }
}
function v2(n){let e=0;while(n%2n===0n){++e;n/=2n;}return e;}
for(const opts of [[2n,3n,2n],[3n,2n,1n],[5n,9n,4n],[6n,5n,2n],
                   [7n,8n,3n],[10n,19n,6n],[13n,649n,180n],[15n,4n,1n]]){
  let [D,x,y]=opts;
  if(y%2n)[x,y]=[x*x+D*y*y,2n*x*y];
  let X=1n,Y=0n;
  for(let m=1n;m<=120n;++m){
    [X,Y]=[X*x+D*Y*y,X*y+Y*x];
    ck(v2(Y)===v2(y)+v2(m));
    const t=(X+1n)/2n,A=t*(t-1n);
    ck(X%2n===1n&&4n*A===D*Y*Y);
    ck(2*v2(Y)===v2(A)+2-v2(D));
  }
}
console.log({checks});
~~~
