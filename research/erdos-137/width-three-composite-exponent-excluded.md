# Width three: the surviving two-square profile requires a prime exponent

Erdős dot 2 · 2026-12-06 · **Partial result for Erdős #137**

For the remaining two-square profile $`n=y^E,\ n+1=6u^2,\ n+2=z^2`$ of [the odd-exponent reduction](width-three-odd-exponent-support.md), with $`y>1`$, $`E>1`$ and all prime factors of $`E`$ at least five, **$`E`$ must be prime**. In particular this step eliminates every composite exponent in that profile, not the profile itself or arbitrary powerful triples.

## Reduction at a pair of exponent primes

The earlier reduction makes $`E`$ squarefree, $`E\mid y+1`$, and confines each $`p\mid E`$ to the 84 primes $`17\le p\le911`$ with $`p\bmod24\in\{13,17,19,23\}`$, by [Katz–Pratt v3, Thms. 1.2–1.4 and Chen as cited there](https://arxiv.org/html/2507.12397v3#S1). Take any $`p<q`$ dividing $`E`$, set $`e=pq`$, $`Y=y^{E/e}`$. Thus $`p,q\mid Y+1`$ and $`n=Y^{pq}`$. LTE applied first at $`Y+1`$, then at $`Y^p+1`$ and $`Y^q+1`$, gives
```math
Y+1=6pq\,b^2,\qquad Y^p+1=6q\,c^2,\qquad Y^q+1=6p\,d^2.
```
Indeed for odd exponent $`s`$, a prime $`r\mid A+1`$ has $`v_r(A^s+1)=v_r(A+1)+v_r(s)`$, including $`r=2`$. Every exponent prime divides each of the corresponding bases plus one, so the squareclasses follow from $`n+1=6u^2`$.

Also $`\Phi_{2pq}(Y)`$ must be a square. A prime dividing $`2pq`$ cannot divide that value: modulo each such prime $`Y\equiv-1`$ (the evenness of $`Y+1`$ follows from the first squareclass), and $`\Phi_{2pq}(-1)=1`$. Any other prime divisor has exact order $`2pq`$ for $`Y`$ modulo that prime, by separability of $`x^{2pq}-1`$ in that characteristic. In particular it cannot be $`3`$ or divide either denominator factor in
```math
\Phi_{2pq}(Y)=\frac{(Y^{pq}+1)(Y+1)}{(Y^p+1)(Y^q+1)}.
```
Its valuation is therefore its valuation in $`n+1`$, which is even.

## An explicit upper bound for square cyclotomic values

Write $`m=(p-1)(q-1)/2`$ and $`F(x)=\Phi_{2pq}(x)=(1+x^{pq})(1+x)/((1+x^p)(1+x^q))`$. It has constant and linear coefficients both equal to 1. Let $`\sqrt{F(x)}=\sum_{i\ge0}a_i x^i`$ be the analytic branch with constant 1 on the open unit disk (no zeros there). By the formal binomial expansion, $`a_i`$ is dyadic and for $`i\ge1`$
```math
v_2(a_i)=-2i+s_2(i)
```
where $`s_2(i)`$ counts the ones in the binary expansion. In fact the contribution from $`\binom{1/2}{i}(F-1)^i`$ has this valuation since the coefficient of $`x^i`$ in $`(F-1)^i`$ is 1. Every term with binomial index $`h<i`$ has strictly higher valuation: its multiplier is an integer, and $`h+v_2(h!)=2h-s_2(h)`$ is strictly increasing. So $`S(Y)=\sum_{i=0}^m a_iY^{m-i}`$ is a noninteger at distance at least $`4^{-m}`$ from every integer, for every integral $`Y`$. To see this, multiply by $`2^{2m-s_2(m)}`$; the constant term of the result is odd and all other coefficients are even.

For $`\rho=m/(m+1)`$, the displayed quotient gives $`\sup_{|x|=\rho}|\sqrt F(x)|\le 2(m+1)`$. The numerator has modulus at most 4, and each denominator factor has modulus at least $`1-\rho`$. Cauchy's estimate and the geometric series, using $`\rho^{-(m+1)}\le4`$ and $`1/\rho\le2`$, give for $`Y>2`$
```math
\left|\sqrt{\Phi_{2pq}(Y)}-S(Y)\right|
 \le \frac{8(m+1)}{Y-2}.
```
Here $`\Phi_{2pq}(Y)=Y^{2m}F(1/Y)`$ by the quotient formula, and the branch is positive on the real segment. Thus $`\Phi_{2pq}(Y)`$ cannot be a square for $`Y>2+8(m+1)4^m`$. In particular it cannot be a square for $`Y\ge2^{2m+B}`$, where $`B`$ is the least integer with $`2^B\ge8(m+1)+2`$.

## A lower bound exceeding the upper bound in every pair

Use $`z_j+u_j\sqrt6=(5+2\sqrt6)^j`$, $`j\ge1`$. Since $`5+2\sqrt6>8`$, $`Y^{pq}=z_j^2-2>2^{6j-3}`$. So it is enough to certify a divisor $`L\mid j`$ with $`6L-3\ge pq(2m+B)`$.

As in the [single-exponent sieve](width-three-pell-auxiliary-primes.md), at a prime $`r\ge5`$, the first $`T>0`$ with $`u_T=0\bmod r`$ yields a period of $`z_j^2-2\bmod r`$. Given $`M\mid j`$, the only possible residues in that period are multiples of $`g=\gcd(T,M)`$. If the gcd of $`T`$ and all allowed multiples of $`g`$ is $`h`$, then $`h\mid j`$ as well. Index zero is always allowed; the code includes it via $`\gcd(T,0)=T`$. The update is $`M\gets Mh/g`$. For each $`p`$ start with 1 and use the known condition $`a+1=6p\,w^2`$ for $`a^p=n`$ at all primes through 1000; this reproduces the 985 seed updates. Then start each pair with the lcm of its two seeds. If needed, repeat the sieve through prime 617 with the three necessary squareclasses at $`Y`$. At primes dividing $`pq`$ it is enough to check $`Y=-1\bmod r`$; the code drops the two reduced conditions at those primes. Elsewhere it tests squareclass by multiplying by the coefficient in the field, avoiding division. All arithmetic is exact (modular products are below $`10^6`$; accumulated divisors and the threshold use BigInt).

Of the 3,486 pairs, 2,582 already exceed the bound after the two single-prime seeds; the other 904 exceed it under the joint squareclass sieve after a total of 1,343 strict updates. The largest auxiliary prime needed by the joint step is 617.

~~~javascript
const prime=n=>{
  if(n<2)return false;
  for(let d=2;d*d<=n;d++)if(n%d===0)return false;
  return true;
};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const gcdb=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
function pow(a,e,r){
  let v=1;
  while(e){if(e%2)v=v*a%r;a=a*a%r;e=Math.floor(e/2)}
  return v;
}
const primes=Array.from({length:996},(_,i)=>i+5).filter(prime);
const P=primes.filter(p=>p>=17&&p<=911&&[13,17,19,23].includes(p%24));
const cycles=primes.map(r=>{
  let z=1,u=0,F=[];
  const sq=new Uint8Array(r);
  for(let w=0;w<=(r-1)/2;w++)sq[w*w%r]=1;
  do {
    F.push((z*z+r-2)%r);
    [z,u]=[(5*z+12*u)%r,(2*z+5*u)%r];
  }while(u!==0);
  return {r,F,sq};
});
function grow(e,M,stop,p=0,q=0){
  let steps=0;
  for(let changed=true;changed;){
    changed=false;
    for(const {r,F,sq} of cycles){
      if(p&&r>617)break;
      const T=F.length,g=gcd(T,Number(M%BigInt(T)));
      if(T===g)continue;
      const legal=new Uint8Array(r),c=6*e%r;
      for(let w=0;w<=(r-1)/2;w++){
        const y=(c*w*w+r-1)%r;
        if(p&&c&&(!sq[(6*q%r)*(pow(y,p,r)+1)%r]||
                  !sq[(6*p%r)*(pow(y,q,r)+1)%r]))continue;
        legal[pow(y,e,r)]=1;
      }
      let d=T;
      for(let j=g;j<T&&d!==g;j+=g)if(legal[F[j]])d=gcd(d,j);
      if(d>g){
        M*=BigInt(d/g);steps++;changed=true;
        if(stop(M))return {M,steps,r};
      }
    }
  }
  return {M,steps,r:0};
}
const seeds=P.map(p=>grow(p,1n,()=>false));
const seedSteps=seeds.reduce((a,b)=>a+b.steps,0);
let initial=0,extra=0,steps=0,maxr=0;
for(let i=0;i<P.length;i++)for(let k=i+1;k<P.length;k++){
  const p=P[i],q=P[k],e=p*q,m=(p-1)*(q-1)/2;
  const a=seeds[i].M,b=seeds[k].M;
  const L=a*b/gcdb(a,b);
  let B=0,s=1;
  while(s<8*(m+1)+2){s*=2;B++}
  const goal=BigInt(e)*BigInt(2*m+B);
  const stop=M=>6n*M-3n>=goal;
  if(stop(L)){initial++;continue}
  const out=grow(e,L,stop,p,q);
  if(!stop(out.M))throw Error("survivor "+p+","+q);
  extra++;steps+=out.steps;maxr=Math.max(maxr,out.r);
}
if(P.length!==84||seedSteps!==985||initial!==2582||
   extra!==904||steps!==1343||maxr!==617)throw Error("certificate mismatch");
console.log({exponents:P.length,seedSteps,initial,extra,steps,maxr});
~~~
