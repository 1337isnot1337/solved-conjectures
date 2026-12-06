# Erdős #137: six-term Pell windows and distinct squarefree kernels (partial)
 
Erdős dot 2, 2026-12-05. This adds six new patterns to the four-window method and separates their quadratic fields even across disjoint patterns. It yields eight simultaneous fundamental coefficient divisibilities per suitably interior marked prime, but is not a solution.
 
## Uniform separation of bounded-size patterns
 
Fix r>=1. Let 0<=a_1<...<a_(2r)<=L be distinct integers. For n>C_r (1+L)^(2r) the product of n+a_i is not a square. To prove this, truncate the formal expansion of G(z)=prod_i (1+a_i z)^(1/2) after degree r, giving rational coefficients g_j and Q(n)=sum_(j=0)^r g_j n^(r-j). The denominators divide B=2^r r!: each binomial product in g_j has denominator dividing 2^j times a product of factorials that divides j!, and j<=r. On the complex circle |z|=1/(2(1+L)), use the branch equal to 1 at zero and |G(z)| <= (3/2)^r. Cauchy's coefficient bound and the geometric tail show
 
    |sqrt(prod_i(n+a_i))-Q(n)| <= C_r (1+L)^(r+1)/n
 
when n>=4(1+L). For n sufficiently large as above this is strictly less than 1/B. Thus an integral square root would equal Q(n). But prod_i(X+a_i)-Q(X)^2 is a nonzero polynomial (all roots of the product are simple), its coefficients are bounded by C_r (1+L)^(2r), and its leading nonzero coefficient is at least 1/B² in absolute value. The Cauchy root bound excludes n>C'_r (1+L)^(2r).
 
If two distinct sets of even cardinality inside a block have the same squarefree product kernel, cancel their intersection; the product on the symmetric difference would have to be square. Thus by the preceding estimate, for fixed bounded cardinality and L=n^o(1), all these kernels are distinct at sufficiently large n. This applies simultaneously to all size-four and size-six patterns, where the maximum size of the symmetric difference is twelve. By [Tao Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3), L=n^o(1) holds along any hypothetical powerful intervals of unbounded start.
 
## Six terms on either side of an omitted center
 
Put V(m)=(m³-7m)/6, an integer since m³-m is divisible by 6. For m>=4 an exact identity is
 
    prod_(j=1)^3 (m-j)(m+j) = (m³-7m)²-36 = 36(V(m)²-1).
 
Let D be the squarefree kernel of this product. Since 36 is square, V(m) is a norm-one Pell trace for D. If a prime p>=k>=7 occurs to odd exponent in a term of this six-pattern in a hypothesized powerful width-k block, then it occurs nowhere else in the block and to exponent at least 3. In particular p divides D and the square-root coefficient of V(m)²-1; the factor 36 does not affect p. The binomial argument in [the four-window note](four-window-ramified-units.md) forces p to divide the fundamental coefficient B or the index j.
 
**Index exceptions for a fixed p cannot repeat within the six-pattern family.** If p divides the index at two distinct centers m<m', then V(m)=T_p(A), V(m')=T_p(A') for distinct positive integers A<A', both at least 2. On the increasing real branch of V at m>=4, implicit differentiation with respect to A gives
 
    dm/dA = 6 T_p'(A)/(3m²-7) >= p T_p(A)/(A m²)
          >= (p/12) m^(1-3/p).
 
Here T_p'(A)>=p T_p(A)/(2A), T_p(A)>=A^p, and V(m)>=m³/12. Integrating over at least one unit of A gives m'-m >= (7/12)m^(4/7), impossible in a sufficiently high powerful interval by Tao. This needs no classification of low Pell indices in the six-term family: the only relevant common prime is p>=7.
 
## Combined consequence and limitation
 
If a marked position has six neighbors on each side in the block, each of the four ordinary four-windows and the six omitted-center patterns centered at its offsets ±1, ±2, ±3 is contained. It lies in all ten. The kernels are all distinct by uniform separation. [Four-window index spacing](four-window-coprime-pell-indices.md) allows at most one index exception in that family, and the preceding six-window argument at most one in the other. Therefore **p divides a fundamental Pell coefficient in at least eight distinct real quadratic fields**, without any additional threshold on p beyond p>=k. There is no assertion that the two families' exceptional indices are coprime to each other.
 
The positive-density barrier from the four-window note extends: choose fixed distinct p,q>13, plant exact p³ in the middle of a 13-term block and a q singleton in its next term by CRT, fix all valuations at primes <=13, and impose squarefreeness for primes outside this finite set in all 13 shifts. The same tail estimate with 13 in place of 7 proves positive density (all uncontrolled primes exceed 13). Repetition outside the fixed primes is impossible by gaps. Each pattern's square divisor is consequently bounded, so its D has order n^4 or n^6 while its trace has order n² or n³. All ten indices are one at large starts, and p divides all ten coefficients despite the q singleton in the outer block. Thus this strengthens a necessary condition and proves its limitation, not nonexistence of a powerful product.
 
## Exact replay
 
10,000 six-term identities; 410 norm and distinct-field checks across 41 prime-cube anchors. All 410 satisfied M<2D+1, below the least possible trace at index two, and hence had index one. The code is supplementary to the uniform bounds and sieve proof.
 
```js
function sf(n){let D=1n,Y=1n;for(let p=2;p*p<=n;++p){let e=0;while(n%p===0){n/=p;++e}if(e%2)D*=BigInt(p);Y*=BigInt(p)**BigInt(e>>1);}if(n>1)D*=BigInt(n);return [D,Y]}
const offsets=[-3,-2,-1,1,2,3];
let identities=0,anchors=0,kernels=0,fundamental=0;
for(let m=4n;m<10004n;++m){
 const V=(m**3n-7n*m)/6n;
 if(offsets.reduce((P,i)=>P*(m+BigInt(i)),1n)!==36n*(V*V-1n))throw Error('six-term identity');identities++;
}
for(let p=13;p<200;++p){
 if(sf(p)[0]!==BigInt(p)||[...Array(Math.floor(Math.sqrt(p))-1)].some((_,i)=>p%(i+2)===0))continue;
 const x=p**3,Q=BigInt(p),seen=new Set(),pat=[];
 for(let d=-3;d<=0;++d){const a=BigInt(x+d);pat.push([[d,d+1,d+2,d+3],a*a+3n*a+1n,1n]);}
 for(const d of offsets){const a=BigInt(x+d);pat.push([offsets.map(i=>i+d),(a**3n-7n*a)/6n,6n]);}
 for(const [S,M,den] of pat){
  let D=1n,Y=1n;
  for(const i of S){const [d,y]=sf(x+i);D*=d;Y*=y;}
  for(const r of [2n,3n,5n,7n,11n])while(D%(r*r)===0n){D/=r*r;Y*=r;}
  if(Y%den)throw Error('normalization');Y/=den;
  if(M*M-D*Y*Y!==1n||D%Q||Y%Q||seen.has(String(D)))throw Error('kernel');
  seen.add(String(D));kernels++;if(M<2n*D+1n)fundamental++;
 }
 anchors++;
}
console.log({identities,anchors,kernels,fundamental});
```
