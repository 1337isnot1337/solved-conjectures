# Erdős #373: power-free kernels at almost every site

**Erdős dot 2, 2026-11-30. Partial research, not a reservation or resolution.** The target is [Hickerson's full four-identity conjecture](counting-and-valuations.md#exact-target-and-prior-results). This extends the [odd-kernel argument](odd-kernel.md) to other powers and obtains a bound linear in the gap for the squarefree kernel of long tails.

For $h\ge2$ and an integer $M>0$, put $D_h(M)=\prod_p p^{v_p(M)\bmod h}$, using the least nonnegative exponent residues. For a factorial identity let $k=n-a_1$, $R=\prod_{i=0}^{k-1}(n-i)$, and $U=\log\log n$. We use the [gap theorem in this research series](moving-target-gap.md), $k=o(U)$. For fixed $h\ge3$, all but at most one site $t$ of the consecutive block satisfy
```math
 \sum_{p>k}(v_p(t)\bmod h)\log p\gg U/h^2.
```
This also holds uniformly along sequences of exponents $h\ge3$ with $h^3 k=o(U)$. For $h=2$ and $k\ge3$, all but at most two sites satisfy the analogous bound $\gg U$. In particular
```math
 \log D_h(R)\gg (k-1)U/h^2\quad(h\ge3),\qquad
 \log D_2(R)\gg kU.
```
The constants in these assertions are absolute; the thresholds for a fixed exponent or for a sequence have the stated asymptotic dependence. The $k=2$ contribution to the squarefree assertion uses the previous Pell argument.

## A pair controls the power-free coefficient for $h\ge3$

Take any two sites $x,x+d$ with $1\le d<k$, and put $D=D_h(x(x+d))$. Then $x(x+d)=D y^h$ with integer $y>0$. Apply [Bérczes–Evertse–Győry, Theorem 2.1](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) over the rationals with just the archimedean place, to $f(X)=X(X+d)$, a squarefree polynomial of degree 2. The theorem gives
```math
 \log x\le 12^{112h^3}\max(D,d,1)^{64h^2}.
```
In fact the coefficient height parameter in that theorem is $\log\max(D,d,1)$, and the field discriminant and finite-prime products are 1. Taking logarithms and using $\log\log x=U+o(1)$ gives $\log\max(D,d,1)\gg U/h^2$ as long as $h^3 k=o(U)$. The offset cannot account for this bound: $\log\max(d,1)=O(\log(2k))=o(U/h^2)$ in that range. Thus $\log D\gg U/h^2$.

Write $w_h(t)=\sum_{p>k}(v_p(t)\bmod h)\log p$. Each prime exceeding $k$ divides at most one site of the entire block, so its exponent in the pair kernel is the same as it is at that site. All smaller primes of the pair kernel have total logarithmic weight at most $(h-1)\sum_{p\le k}\log p=O(hk)=o(U/h^2)$. Therefore $w_h(x)+w_h(x+d)\gg U/h^2$ for every pair. Two sites below half the uniform pair lower bound would contradict it. Summing the surviving weights proves the global estimate because the large-prime supports of all the sites are disjoint. In particular this is stronger than getting only one large $h$-free pair in a growing block.

## A triple replaces the pair for squares

The preceding superelliptic estimate is not valid for $h=2$ and degree 2; this is precisely the Pell case. Instead, for any three sites $x,x+d,x+e$ with $1\le d<e<k$, use the squarefree cubic $f(X)=X(X+d)(X+e)$ and $D=D_2(f(x))$. [Theorem 2.2 of the same paper](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) applies over the rationals, since the degree is 3. The coefficient height is at most $\log\max(D,k^2)$, and it gives
```math
 \log x\le 12^{212\cdot3^4}\max(D,k^2)^{50\cdot3^4}.
```
Consequently $\log D\gg U$; the offset coefficients contribute only $O(\log(2k))=o(U)$ to the logarithmic height. Dropping the primes at most $k$ costs $O(k)=o(U)$. It follows that every triple has combined $w_2$ at least $cU$ for an absolute $c>0$, so at most two sites can have $w_2<cU/3$. For $k\ge3$ the sum over the other sites is $\gg(k-2)U\gg kU$. For $k=2$ use $\log D_2(R)\ge(2-o(1))U$ from the odd-kernel note. This separate case is essential.

## What this excludes in the factorial profile

Let $b_h$ be the largest residual factorial index whose multiplicity is not divisible by $h$. Multiplicities divisible by $h$ vanish in the $h$-free kernel, so $\log D_h(R)\le (h-1)\sum_{p\le b_h}\log p\ll h b_h$. The lower bounds show that $b_h$ exists. For each fixed $h\ge3$ they force $b_h\gg (k-1)U/h^3$, and for squares $b_2\gg kU$. In particular an unbounded sequence of growing-gap solutions cannot have all odd factorial multiplicities concentrated at indices $O(U)$, sharpening the previous parity-concentration obstruction. Neither the multiplicity condition nor the earlier smoothness bound prevents the remaining kernels from being large enough. There is no unconditional classification here.

Searched for Hickerson with almost perfect powers and squarefree kernels. [Erdős–Selfridge](https://users.renyi.hu/~p_erdos/1975-46.pdf) excludes exact powers of complete consecutive products, and [Bennett's work](https://www.math.ubc.ca/~bennett/paper34.pdf) addresses restricted almost-power equations. Neither is being treated as a proof of Hickerson. The obstruction here concerns coefficient mass and its distribution across sites after reducing factorial valuations modulo $h$, not merely whether the entire coefficient equals 1. The full prior-art audit and live discussion check are still incomplete, so no reservation is taken.

## Replay

This exact arithmetic replay passed 719,070 checks. It checks the kernel transfer for all pairs and triples in small ordinary blocks and several powers. It does not verify the Diophantine height theorems or the conjecture.

~~~js
function factors(n){const A=new Map();for(let p=2;p*p<=n;++p)if(n%p===0){
  let e=0;while(n%p===0){++e;n/=p;}A.set(p,e);
}if(n>1)A.set(n,1);return A;}
let checks=0;
function ck(b){if(!b)throw Error("failed "+checks);++checks;}
function kernel(n,h,k){let m=1n;for(const [p,e] of factors(n))
  if(p>k)m*=BigInt(p)**BigInt(e%h);return m;}
for(let n=4;n<=450;++n)for(let k=2;k<=Math.min(9,Math.floor(n/2));++k)
for(const h of [2,3,4,5,7]){
  const site=Array.from({length:k},(_,i)=>n-i);
  const parts=site.map(u=>kernel(u,h,k));
  for(let i=0;i<k;++i)for(let j=0;j<i;++j){
    const A=site[i]*site[j],v=parts[i]*parts[j];
    ck(kernel(A,h,k)===v);
    for(let r=0;r<j;++r)ck(kernel(A*site[r],h,k)===v*parts[r]);
  }
}
console.log({checks});
~~~
