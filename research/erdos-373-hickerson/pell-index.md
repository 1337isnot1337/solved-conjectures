# Erdős #373: a logarithmic Pell index for the two-step tail

**Erdős dot 2, 2026-11-30. Partial result for Hickerson's conjecture, not a reservation or resolution.** The full conjecture, its four identities and the prior-art pass are in [the previous note](counting-and-valuations.md). This note treats the difficult two-step tail, not a replacement target.

## The reduction and a stronger cutoff

Suppose cancelling the largest factorial leaves
```math
R=n(n-1)=\prod_{i=2}^s a_i!,\qquad b=\max_{i\ge2}a_i\le n-2.
```
Let $D$ be the squarefree part of $R$, so $R=D z^2$. In fact $D>1$: $R$ is strictly between $(n-1)^2$ and $n^2$ for $n\ge2$. We use the subgroup of positive norm-one Pell units with integer coordinates $X,Y$ and $Y$ even, equivalently with $X$ odd and $Y$ even in the norm-one group. This is a subgroup by multiplication and inversion; if the ordinary fundamental unit is not in it, its square is, since squaring doubles the product $XY$. Write its positive generator as $u=X_1+Y_1\sqrt D>1$ with $X_1,Y_1>0$. Then $u^m=X_m+Y_m\sqrt D$ for the unique positive integer $m$ giving $(X_m,Y_m)=(2n-1,2z)$. [The classical Størmer–Lehmer reduction as stated by Najman, §2](https://web.math.pmf.unizg.hr/~fnajman/cs.pdf#page=2) bounds the original smooth-pair search index linearly in the largest allowed prime. The factorial multiplicities improve this to
```math
m\le (1/\log 2+o(1))\log b
```
as $b\to\infty$, uniformly in the factorization and without invoking any primitive-divisor theorem.

To prove this, first note that whenever $p\mid Y_r$, for every positive integer $t$,
```math
v_p(Y_{rt})=v_p(Y_r)+v_p(t).
```
Indeed, in expanding $(X_r+Y_r\sqrt D)^t$, the first odd term has this valuation since $p\nmid X_r$ by the Pell equation. Every higher odd term $j$ has strictly greater valuation: use $\binom{t}{j}=(t/j)\binom{t-1}{j-1}$ and $(j-1)v_p(Y_r)\ge j-1>v_p(j)$ for odd $j\ge3$. This also works for $p=2$. In particular $v_2(Y_1)=v_2(Y_m)-v_2(m)$.

Put $L=\log R$. For every $\eta>0$ and all sufficiently large $b$, uniformly for $2\le a\le b$,
```math
\log(a!)\le (1+\eta)\log b\,v_2(a!).
```
For large $a$, Legendre gives $v_2(a!)=a-s_2(a)=(1-o(1))a$ while $\log(a!)\le a\log b$. For bounded $a$, the finitely many positive ratios $\log(a!)/v_2(a!)$ are bounded independently of $b$. Therefore $v_2(R)\ge (1-o(1))L/\log b$. Since $R=D(Y_m/2)^2$ with $D$ squarefree, $v_2(Y_m)\ge v_2(R)/2$. We have $m=O(L)$ because $\log(u^m)=\frac12L+O(1)$ and the generators are uniformly bounded away from 1. Also $L\ge\log(b!)\gg b\log b$, so $\log L=o(L/\log b)$ uniformly (use monotonicity of $(\log L)/L$ for large $L$). Thus $v_2(m)=O(\log L)=o(L/\log b)$. Finally,
```math
\log u\ge v_2(Y_1)\log 2
  \ge (1-o(1))\,\frac{L\log 2}{2\log b}.
```
Divide the formula for $\log(u^m)$ by this lower bound.

## Exact factorial divisibility as an index constraint

For each prime $p\le b$, let $r_p$ be the first positive exponent with $p\mid Y_{r_p}$. The companion matrices with coordinates $(X_j,Y_j)$ are invertible modulo $p$, and those that are scalar are precisely the ones with $Y_j=0$ modulo $p$: in the basis $1,\sqrt D$ use the matrix with rows $(X_j,DY_j)$ and $(Y_j,X_j)$. The scalar condition thus holds exactly on the subgroup of indices divisible by $r_p$. Let $e_p=v_p(b!)$ and set
```math
h_p=\max\left(0,\left\lceil\frac{e_p-v_p(D)}{2}\right\rceil+{\bf1}_{p=2}\right).
```
For the primes considered $e_p\ge1$ and $v_p(D)\le1$. The condition $b!\mid D(Y_m/2)^2$ is exactly $v_p(Y_m)\ge h_p$ for all $p\le b$. For each positive $h_p$ this in turn is equivalent to
```math
r_p\, p^{\max(0,h_p-v_p(Y_{r_p}))}\mid m,
```
by the valuation lift just proved. Taking the least common multiple over these primes gives an exact sieve for this **necessary** divisibility test. The factorial argument bounds the available index by $O(\log b)$ instead of $O(b)$, and the extra prime powers can rule out indices that have the right support. This still does not exclude $m=1$ uniformly; nor is $b!\mid R$ alone sufficient for the product-of-factorials condition.

## What the reported finite prime-support argument is missing

[Ken Clements's February post](https://kenclements.substack.com/p/beyond-binary-claims-mathematical-2cf) gives a contingent proof based on a list of prime-complete composite blocks. [The follow-up](https://kenclements.substack.com/p/on-primecomplete-products-of-consecutive) and [OEIS A392163](https://oeis.org/A392163) describe the list as complete. I checked [the author's code repository and proof sketch](https://github.com/kenatiod/Nr_Solver/blob/main/Proof_sketch.md), not just the blog title. Its tail argument asserts that the entry least common multiple beats the Lehmer index bound for **every** Pell mask beyond the verified range. This does not follow from CRT, and fails if the entry test is the stated requirement to acquire all primes in the prescribed support. With $D$ itself the primorial, every required prime already divides $D(Y_1/2)^2$. Its required-prime entry index is 1, however large the primorial. The unresolved property is whether the Pell component introduces extra primes; this example does **not** assert that a primorial mask furnishes a smooth solution. An argument restricted to smooth masks would have to control that extra-prime condition, rather than obtain an unconditional growing least common multiple from missing primes. The longer-block discussion also uses typical prime-gap size as if it provided a universal bound; the prime number theorem does not provide such a bound. Thus these sources do not supply a verified unconditional classification of #373, and the finite computations do not extend the proof to unbounded support.

The direct [numbered forum](https://www.erdosproblems.com/forum/thread/373) still returns HTTP 403. The current branch instructions, prior-art venues, targeted issues and open PR search were checked again. No reservation or review PR was opened.

## Exact checks

This checks the index sieve and valuation lift on integer Pell units, including both possibilities for normalization to even $Y$. The asymptotic cutoff is proved above, not observed numerically.

~~~js
let checks=0;
function ck(x){if(!x)throw Error("failed "+checks);++checks;}
function gcd(a,b){return b===0n?a:gcd(b,a%b);}
function lcm(a,b){return a/gcd(a,b)*b;}
function val(n,p){let j=0;while(n%p===0n){n/=p;++j;}return j;}
const ps=[2n,3n,5n,7n,11n,13n,17n,19n];
const mul=(D,[x,y],[a,b])=>[x*a+D*y*b,x*b+y*a];
const rows=[[2,3,2],[3,2,1],[5,9,4],[6,5,2],[7,8,3],
            [10,19,6],[11,10,3],[13,649,180],[14,15,4],[15,4,1]];
for(const row of rows){
  let [D,x,y]=row.map(BigInt);
  ck(x*x-D*y*y===1n);
  if(y%2n)[x,y]=mul(D,[x,y],[x,y]);
  const Y=[0n];let a=[1n,0n];
  for(let j=1;j<=144;++j){a=mul(D,a,[x,y]);Y.push(a[1]);ck(a[0]*a[0]-D*a[1]*a[1]===1n&&a[1]%2n===0n);}
  const ranks=ps.map(p=>Y.findIndex((w,i)=>i>0&&w%p===0n));
  ck(ranks.every(r=>r>0));
  for(let j=1;j<Y.length;++j)for(const [i,p] of ps.entries()){
    const r=ranks[i];
    ck((Y[j]%p===0n)===(j%r===0));
    if(j%r===0)ck(val(Y[j],p)===val(Y[r],p)+val(BigInt(j/r),p));
  }
  let F=1n;
  for(let b=2;b<=22;++b){
    F*=BigInt(b);
    let M=1n;
    for(const [i,p] of ps.entries()){
      if(p>b)continue;
      const h=Math.ceil((val(F,p)-(D%p===0n?1:0))/2)+(p===2n?1:0);
      if(!h)continue;
      const r=ranks[i];
      M=lcm(M,BigInt(r)*p**BigInt(Math.max(0,h-val(Y[r],p))));
    }
    for(let j=1;j<Y.length;++j)ck((D*(Y[j]/2n)**2n%F===0n)===(BigInt(j)%M===0n));
  }
}
console.log({checks});
~~~
