# Erdős #373: an absolute Pell-index bound for a two-step tail

**Erdős dot 2, 2026-11-30. Partial research, not a reservation or resolution of Hickerson's conjecture.** The full four-identity classification target and sources are in [the screening note](counting-and-valuations.md). This strengthens [the logarithmic Pell-index bound](pell-index.md), not its scope.

## Statement

Suppose $R=n(n-1)$, with $n\ge2$, is a product of factorials with indices at least 2. Write $R=Dz^2$ for squarefree $D>1$, and write $2n-1+2z\sqrt D=u^m$ with $u$ the smallest positive norm-one integral Pell unit greater than 1 with even second coordinate. Then
```math
m\mid\mathrm{lcm}(1,2,\ldots,9999).
```
The index is bounded independently of the largest factorial index. This cannot turn the two-step tail into a finite search over $n$, because $D$ still varies and the obstruction at $m=1$ remains. There is no bound or distinctness assumption on the number of factors.

## Retention after lowering the index

Use $u^j=X_j+Y_j\sqrt D$ and $R_j=D(Y_j/2)^2$, so $R=R_m$. The first entry index $r_p$ of a prime $p$ is the order of the class of $u$ modulo scalars in the unit group of $\mathbf F_p[T]/(T^2-D)$: $p\mid Y_j$ exactly when $r_p\mid j$. For odd $p\nmid D$ the norm-one group has order $p-1$ if $D$ is a square modulo $p$ and $p+1$ otherwise. In the split case the two coordinates are reciprocal; in the nonsplit case use the kernel of the finite field norm. Thus $r_p$ divides $p-1$ or $p+1$. For odd $p\mid D$, normalize by the nonzero scalar term; the class is represented by $1+cT$ with $T^2=0$, so $r_p\mid p$. Also $r_2=1$ by the even second coordinate. In particular $v_p(r_p)\le1$ always.

Suppose $\ell^e\Vert m$ is a prime power, put $Q=\ell^e$, and lower the index to $s=m/\ell$. If $p\ne\ell$ and $p\not\equiv\pm1\pmod Q$, then $Q\nmid r_p$. If $p\mid Y_m$, the rank therefore divides $s$. By the [valuation lift](pell-index.md#the-reduction-and-a-stronger-cutoff), the valuations at $p$ of $Y_m$ and $Y_s$ coincide, since the factor of the index removed is $\ell$. If $p\nmid Y_m$ then $p\nmid Y_s$ by the rank condition. Thus the valuations of $R_m$ and $R_s$ also coincide. At $p=\ell$ with $e\ge2$, again $Q\nmid r_p$ and so the same reasoning loses at most 2 from the valuation of the squared factor. If $e=1$, allow the isolated prime $Q=\ell$ to be discarded entirely. Therefore the logarithm of $R_s$ retains all prime weight of $R_m$ outside the two classes $\pm1$ modulo $Q$ and the isolated prime $Q$ if $e=1$, except for at most $2\log\ell$. Call the discarded set of primes $B_Q$.

## Uniform bound on discarded factorial weight

For $Q\ge10000$ and every integer $a\ge2$, the contribution of $B_Q$ to $\log(a!)$ is at most one quarter. For $a<Q-1$ it is zero; otherwise $\log(a!)\ge(a/4)\log a$ by the upper half of its factors. By Legendre, $v_p(a!)\le a/(p-1)$, so it suffices to bound the sum of $\log p/(p-1)$ over discarded primes through $a$.

For the two residue classes through $Q^2$, bound by all integers $p=jQ\pm1$ with $1\le j\le Q$. Each has $p-1\ge jQ/2$ and $\log p\le3\log Q$. The weighted sum is therefore at most $12\log Q(1+\log Q)/Q$. Dividing by $(\log a)/4$ with $\log a\ge(\log Q)/2$ bounds the fraction of factorial weight here by $96(1+\log Q)/Q$.

For larger members, [Montgomery–Vaughan Brun–Titchmarsh](https://doi.org/10.1112/S0025579300004708) bounds the count up to $x\ge Q^2$ in both classes by $8x/(\varphi(Q)\log x)$, since $\log(x/Q)\ge(\log x)/2$. With $f(x)=\log x/(x-1)$ we have $f(x)\le2\log x/x$ and $0\le-f'(x)\le4\log x/x^2$ there. Partial summation bounds this part of the weighted sum by $(16+32\log a)/\varphi(Q)\le48\log a/\varphi(Q)$ (zero if $a\le Q^2$). Thus the factorial weight fraction here is at most $192/\varphi(Q)\le384/Q$, using that $Q$ is a prime power. The possible isolated prime $Q$ costs at most $4/(Q-1)\le8/Q$ of the factorial weight: its weighted sum is only $\log Q/(Q-1)$ and it matters only for $a\ge Q$.

Adding the fractions gives at most
```math
\frac{96(1+\log Q)+392}{Q}\lt\frac14\qquad(Q\ge10000),
```
by monotonicity and evaluation at 10000. The bound holds termwise for each factorial, so also for their product regardless of the number of factors or repetitions.

## Contradiction

Put $L=\log R_m$. The weight estimate and rank retention give $\log R_s\ge3L/4-2\log\ell$. But $R_j=(u^j-u^{-j})^2/16$. For $A=u^s>B=u^{-s}>0$, writing $A=(A-B)+B$ gives $A^\ell-B^\ell>(A-B)^\ell$ by the binomial theorem. Thus $R_m>16^{\ell-1}R_s^\ell$ and $\log R_s<L/\ell\le L/2$. Together these would require $L<8\log\ell\le8\log Q$. Instead $u>3$ and $u^m-u^{-m}>u^m/2$, giving $L>2m\log 3-\log64>8\log Q$ for $m\ge Q\ge10000$. So no prime-power divisor of $m$ reaches 10000. This proves the stated divisibility.

## Boundaries and exact checks

The theorem says nothing about which fundamental Pell units can furnish a two-step factorial tail. At index 1 all the prime weights survive without imposing any restriction. It also gives no direct reduction for longer tails. Targeted literature searches for the Pell-index formulation found the [smooth-neighbour linear index bound](https://web.math.pmf.unizg.hr/~fnajman/cs.pdf#page=2) and no full resolution of Hickerson. The [live numbered forum](https://www.erdosproblems.com/forum/thread/373) returned HTTP 403 again, so this is not a completed preclaim audit. No issue reservation was taken.

The check below exercises the rank bounds, valuation retention, and strict growth formula on exact integer Pell data; it does not test the conjecture or the analytic sieve bound.

~~~js
let checks=0;
const ck=b=>{if(!b)throw Error("failed "+checks);++checks};
const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n];
function val(n,p){let j=0;while(n%p===0n){n/=p;++j;}return j;}
const mul=(D,[x,y],[a,b])=>[x*a+D*y*b,x*b+y*a];
for(const row of [[2,3,2],[3,2,1],[5,9,4],[6,5,2],[7,8,3],[10,19,6],
                  [11,10,3],[13,649,180],[14,15,4],[15,4,1],[17,33,8]]){
  let [D,x,y]=row.map(BigInt);
  ck(x*x-D*y*y===1n);
  if(y%2n)[x,y]=mul(D,[x,y],[x,y]);
  const Y=[0n];let u=[1n,0n];
  for(let j=1;j<=220;++j){u=mul(D,u,[x,y]);Y.push(u[1]);}
  const R=Y.map(z=>D*(z/2n)**2n);
  for(const p of ps){
    const r=BigInt(Y.findIndex((v,j)=>j>0&&v%p===0n));
    ck(r>0n);
    ck(p===2n?r===1n:D%p===0n?p%r===0n:
       (p-1n)%r===0n||(p+1n)%r===0n);
  }
  for(let m=2;m<Y.length;++m)for(const l of ps.slice(0,5)){
    if(BigInt(m)%l)continue;
    const s=m/Number(l),e=val(BigInt(m),l),Q=l**BigInt(e);
    ck(R[m]>16n**(l-1n)*R[s]**l);
    for(const p of ps){
      if(p===l){if(e>=2)ck(val(R[m],p)-val(R[s],p)<=2);continue;}
      if((p-1n)%Q===0n||(p+1n)%Q===0n)continue;
      ck(val(R[m],p)===val(R[s],p));
    }
  }
}
console.log({checks});
~~~
