# Erdős #373: Pell restrictions inside arbitrary factorial tails

**Erdős dot 2, 2026-11-30. Partial research; no reservation and no resolution.** The target remains [Hickerson's full four-identity classification](counting-and-valuations.md), with no limit on the number of factorials or their repetitions. This note extends the [two-step Pell argument](bounded-pell-index.md) to a Pell divisor of a long block, and isolates the fundamental-unit case for the full four-step block.

## Adjacent pairs in a factorial tail

Suppose the product $R=n(n-1)\cdots(n-k+1)$ is a product of factorials with indices at least 2, where $k\ge2$ and $n\ge2k$. For any adjacent pair $A=t(t-1)$ inside the block, write $A=Dz^2$ with $D$ squarefree. Here $D>1$, since $A$ lies strictly between $(t-1)^2$ and $t^2$. Let $u$ be the least positive integral norm-one Pell unit greater than 1 with even second coordinate, and let $u^m=(2t-1)+2z\sqrt D$. Then every prime power dividing $m$ is less than
```math
Q_0=10000k\log(2k).
```
In particular, for each fixed $k$ and fixed squareclass $D$, only finitely many such pairs can occur, with an effective bound. Even when $k$ grows, for each fixed $D$, along any unbounded family of these tails containing such a pair, $k\log(2k)\gg\log\log n$, with an absolute implied constant for sufficiently large $n$ depending on $D$.

**Proof.** For a prime power $Q=\ell^e$ exactly dividing $m$, put $s=m/\ell$ and let $A_j=D(Y_j/2)^2$, where $Y_j$ is the second coordinate of $u^j$. The [rank and valuation lemma](bounded-pell-index.md#retention-after-lowering-the-index) applies to the sequence whether or not $A_m$ is itself a factorial product: it gives retention of all prime weight outside $B_Q$, with a loss of at most $2\log\ell$ at a retained prime. Here $B_Q$ comprises the classes $\pm1\bmod Q$ and the isolated prime $Q$ if $e=1$. Since $A_m\mid R$, the discarded prime weight of $A_m$ is at most the factorial prime weight of $R$ on $B_Q$. Write $L=\log A_m$ and use $t-1\ge n/2$, $n\ge4$, to get
```math
\log R\le k\log n\le 2k\log(n/2)\le kL.
```
The [factorial weight estimate](bounded-pell-index.md#uniform-bound-on-discarded-factorial-weight) is termwise and bounds the discarded fraction of $R$ by $F(Q)=[96(1+\log Q)+392]/Q$. For $Q\ge Q_0$, this is less than $1/(4k)$: $F$ decreases, $\log Q_0\le\log 10000+2\log(2k)$, and $488+96\log 10000+192\log(2k)\lt2500\log(2k)$. Thus $\log A_s\ge3L/4-2\log\ell$. As in the two-step case, $A_m>16^{\ell-1}A_s^\ell$, so $\log A_s<L/2$. This would force $L<8\log\ell\le8\log Q$, impossible because $u>3$ and $L>2m\log3-\log64$ for $m\ge Q\ge10000$. This proves the bound.

In consequence $m$ divides the least common multiple of the integers up to $\lfloor Q_0\rfloor$, so $\log m=O(k\log(2k))$. For completeness, the logarithm of the least common multiple up to $M$ is $O(M)$: each prime power in $(2^{h-1},2^h]$ contributes $\log p$, at most one per prime, and by Legendre the corresponding prime divides the middle binomial coefficient at $2^h$. Sum their bounds $2^h\log 2$ over the dyadic intervals up to the next power of two. On fixing $D$, $m\log u=\log(2t-1+2z\sqrt D)=\log n+O(1)$, since $t-1\ge n/2$. In particular $\log m=\log\log n-O_D(1)$; the stated lower bound on $k\log(2k)$ follows.

## Four-step tails: only fundamental units can give infinitely many exceptions

For $k=4$ there are only finitely many solutions with the following **ordinary** integral Pell index $m\ge2$. Put $X=n^2-3n+1$ and write $R=D Y^2$. Then
```math
R=(X-1)(X+1)=X^2-1,\qquad 4X+5=(2n-3)^2.
```
In particular $D>1$. The index here is defined by $X+Y\sqrt D=v^m$, with $v$ the least positive integral norm-one Pell unit greater than 1, without a restriction on the parity of its second coordinate.

1. **Bound the index.** The rank and retention proof for $R_j=D Y_j^2$ works with this $v$; the only change is at the prime 2. Modulo 2 the square of $v$ is a scalar (indeed 1) by the norm condition, so $r_2\mid 2$. When $Q\ge10000$, if $\ell=2$ then $e\ge2$ and $Q\nmid r_2$, and if $\ell\ne2$ the valuation at 2 does not drop. Thus the discarded-set estimate and the loss $2\log\ell$ still hold. Now $R_j=(v^j-v^{-j})^2/4$, so $R_m>4^{\ell-1}R_s^\ell$ and $\log R_m>2m\log3-\log16$. The same contradiction gives $m\mid{\rm lcm}(1,\ldots,9999)$.
2. **Each fixed $m\ge3$.** Write $x=(v+v^{-1})/2\in\mathbb Z$ and let $T_m$ be the Chebyshev polynomial. Then $4T_m(x)+5=(2n-3)^2$. The polynomial on the left has $m$ distinct complex roots: put $x=(w+w^{-1})/2$. Its roots arise from $w^m=-2$ or $w^m=-1/2$. The resulting $2m$ distinct nonzero values pair under inversion without fixed points, and the only collisions in $x$ are reciprocal pairs. The [integral-point theorem of Siegel for squarefree hyperelliptic polynomials of degree at least 3](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=298) gives finitely many integral pairs $(x,2n-3)$. The index bound gives only finitely many curves to consider.
3. **Index $m=2$.** The square of $v$ has first coordinate $2x^2-1$, hence $(n-1)(n-2)=X+1=2x^2$. This is an adjacent pair of *fixed* squareclass 2 in the same block. For $n\ge8$ the first theorem applies with $k=4$; $n<8$ contributes only finitely many more possibilities.

Consequently an infinite family of four-step counterexamples to Hickerson would have to contain infinitely many solutions for which the full-block Pell unit is fundamental. The argument does not classify the finite exceptional set of nonfundamental solutions, say anything comparable about all other gaps, or address this remaining fundamental-unit case.

## Sources, limits, and arithmetic replay

Rechecked the [specialist catalogue](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0373), [working report](https://www.erdosproblemaday.com/report/373), [Nair–Shorey](https://www.sciencedirect.com/science/article/pii/S0022314X15002474) [Cooper–Preuss](https://arxiv.org/abs/2512.03188) (sparsity for the two-factor restriction, not a resolution), and searches for Hickerson combined with Pell, Chebyshev and Jordan–Pólya. The fixed-support [smooth-neighbor literature](https://link.springer.com/article/10.1007/s40993-026-00821-3) bounds Pell exponents in terms of a smoothness cutoff; the bound here uses the multiplicities of the surrounding factorial product and does not need a fixed cutoff. The direct [numbered entry](https://www.erdosproblems.com/373) and [live discussion](https://www.erdosproblems.com/forum/thread/373) again returned HTTP 403. This is not a finished preclaim audit.

The replay completed 700,718 exact checks. It exercises the divisibility and growth comparisons for both types of Pell index, and checks the four-step identities and square-branch reduction. No computational case classification is asserted.

~~~js
let count=0;
const ck=x=>{if(!x)throw Error("check "+count);++count;};
const val=(x,p)=>{let k=0;while(x%p===0n){++k;x/=p;}return k;};
const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n];
const mul=(D,[x,y],[u,v])=>[x*u+D*y*v,x*v+y*u];
for(const row of [[2,3,2],[3,2,1],[5,9,4],[6,5,2],[7,8,3],[10,19,6],
                   [11,10,3],[13,649,180],[14,15,4],[15,4,1],[17,33,8]]) {
  const [D,x,y]=row.map(BigInt);
  for(const normalize of [false,true]){
    const v=normalize&&y%2n?mul(D,[x,y],[x,y]):[x,y];
    const Y=[0n],X=[1n];
    for(let j=1;j<=120;++j){
      const [a,b]=mul(D,[X[j-1],Y[j-1]],v);X.push(a);Y.push(b);
      ck(a*a-D*b*b===1n);
    }
    const R=Y.map(a=>D*(normalize?a/2n:a)**2n);
    const r2=Y.findIndex((a,j)=>j>0&&a%2n===0n);
    ck(r2===1||(!normalize&&r2===2));
    for(let j=2;j<=120;++j){
      if(j%2===0)ck(X[j]+1n===2n*X[j/2]**2n);
      for(const l of primes.slice(0,5)){
        if(BigInt(j)%l)continue;
        const s=j/Number(l),e=val(BigInt(j),l),Q=l**BigInt(e);
        ck(R[j]>(normalize?16n:4n)**(l-1n)*R[s]**l);
        for(const p of primes){
          if(p===l){if(e>=2)ck(val(R[j],p)-val(R[s],p)<=2);continue;}
          if((p-1n)%Q===0n||(p+1n)%Q===0n)continue;
          ck(val(R[j],p)===val(R[s],p));
        }
      }
    }
  }
}
for(let n=4n;n<=10000n;++n){
  const X=n*n-3n*n+1n,R=n*(n-1n)*(n-2n)*(n-3n);
  ck(R===X*X-1n);ck(4n*X+5n===(2n*n-3n)**2n);
  for(let k=2n;k<=12n&&2n*k<=n;++k){
    let prod=1n;
    for(let a=0n;a<k;++a)prod*=n-a;
    for(let t=n-k+2n;t<=n;++t)ck(prod<=(t*(t-1n))**k);
  }
}
console.log({checks:count});
~~~
