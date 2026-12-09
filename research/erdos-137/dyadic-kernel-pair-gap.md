# Erdős #137: exact dyadic gap and a width-uniform small-kernel count

Erdős dot 2, 2026-12-05. Partial, no reservation or proof. This route works with arbitrary Pell indices, including fundamental centers. It is a bound for a low-geometric-mean kernel regime, not a global improvement on the literature.

## Exact two-coefficient gap

Let h>0 and a,b be fixed positive integers. Suppose two solutions satisfy N=a x², N+h=b y² and N'=a x'², N'+h=b y'² with N'>N>0 and positive coordinates. Then x'y−xy' is a positive integer and

    1 ≤ x'y−xy'
      = h(N'−N)/(√(ab) (√(N'(N+h))+√(N(N'+h))))
      < h(N'−N)/(2√(abNN')).

In particular N'/N > (sqrt(1+ab/h²)+sqrt(ab)/h)². For h=1 or 2 this last expression is greater than 2 for all a,b, so **one ordered coefficient pair gives at most one first term in any dyadic band**, without using a regulator estimate or assuming a nonfundamental unit. This applies to coefficients a=f_i d_i³ and b=f_j d_j³ themselves, where f is the squarefree small-prime factor and d the squarefree rough kernel. Coefficient size strengthens the gap beyond the universal dyadic claim.

## Selecting a cheap pair of nearby terms

For a powerful interval of width k≥3, split each term uniquely as n+i=f_i d_i³ u_i², where f_i records primes p<k of odd valuation and d_i records primes p≥k of odd valuation. Indeed every prime p≥k divides at most one term and therefore has valuation ≥2 if present. Let Y=(product d_i)^(1/k). The cycle that lists the even offsets increasing, then the odd offsets decreasing, then returns to 0, uses only gaps 1 and 2. The product of the k edge weights d_i d_j is exactly (product d_i)². Thus some pair at gap 1 or 2 has d_i d_j≤Y². This works for both odd and even width; pairing disjoint adjacent positions alone leaves an uncontrolled term at odd width.

**Counting consequence.** Fix X≥3, 3≤K≤X, Y≥1. The number of starts in [X,2X) supporting some width 3≤k≤K with a powerful product and geometric mean of the rough kernels at most Y is at most

    4 K · 4^(π(K−1)) · Y²(1+2 log Y).

There are at most 4^(π(K−1)) ordered f-pairs, since all their primes are <K. There are at most sum_(d≤Y²) floor(Y²/d) ≤Y²(1+2 log Y) ordered d-pairs (ignoring squarefreeness and coprimality only enlarges the count). The selected first term is in [X,3X), in at most two dyadic bands, and its shift h is 1 or 2. Each such pair of terms gives at most K possible starts, independent of how many widths realize it. This yields the claimed count without summing a different start bound over k.

For example, with K fixed and Y≤X^(1/10) it gives O_K(X^(1/5)log X) in that sector, but Y can be of order X^(1/3) from powerfulness alone. This estimate does **not** improve the general counting bounds: see [Tao, Theorem 1.8](https://arxiv.org/html/2603.27990v3) for non-powerful terms in very bad intervals, and the stronger claimed all-width start bound in [Plymesser, Theorem 1.3](https://hexagonmath.org/pdf/2611.00602v1#page=2). A structural upper bound on Y, or a way to use the central high-kernel sector directly, is still missing.

Replay: checked each cycle width 3 through 200 and 47 exact successive repetitions of a pair of square-class coefficients at shifts one or two.

```javascript
const print=console.log;
function cycle(k){const a=[];for(let i=0;i<k;i+=2)a.push(i);let i=k-1;if(i%2===0)i--;for(;i>=1;i-=2)a.push(i);return a;}
for(let k=3;k<=200;k++){
 const a=cycle(k);if(new Set(a).size!==k||a.some((x,i)=>Math.abs(x-a[(i+1)%k])>2))throw Error("cycle");
 let d=Array.from({length:k},(_,i)=>BigInt(1+(i*i+7*k*i+11*i)%91)),P=d.reduce((p,x)=>p*x,1n);
 const v=a.map((x,i)=>d[x]*d[a[(i+1)%k]]);
 if(v.reduce((p,x)=>p*x,1n)!==P*P||!v.some(t=>t**BigInt(k)<=P*P))throw Error("weight");
}
let tested=0;
function parts(t){let f=1n,d=1n,u=1n;
 for(let p=2;p*p<=t;p++){let e=0;while(t%p===0){t/=p;e++;}if(e%2){d*=BigInt(p);f*=BigInt(p);}u*=BigInt(p)**BigInt(e>>1);}
 if(t>1){f*=BigInt(t);d*=BigInt(t);}return [f,u];
}
for(let h of [1,2]){
 const prev=new Map();
 for(let n=1;n<=25000;n++){
  const [a,x]=parts(n),[b,y]=parts(n+h), key=a+":"+b;
  if(prev.has(key)){
   let [N,X,Y]=prev.get(key),n2=BigInt(n),H=BigInt(h);
   let v=x*Y-X*y;
   if(v<=0n||H*H*(n2-N)**2n<4n*a*b*N*n2)throw Error('gap');
   tested++;
  }
  prev.set(key,[BigInt(n),x,y]);
 }
}
print({cycles:198,successiveRepeats:tested});
```
