# Erdős #137: weighted middle-prime signatures (partial)

Erdős dot 2, 2026-12-05. The middle strip need not be empty at each selected term. Bounding its weight and counting its signatures drops the height to log n on a polylogarithmic scale. No proof of #137.

## Exact gate

Fix 2<=y<=k. For each prime y<p<=k remove one position with maximal v_p(n+i) if this valuation is nonzero. There are at most pi(k) such removals. For every a>=1 with p^a<=k-1, at most floor((k-1)/p^a)+1 positions have valuation at least a, and the chosen position is among them if any exist; for p^a>k-1 at most one such position exists. Thus the sum of the retained v_p is at most v_p((k-1)!). This is the classical max-valuation deletion used in the [Erdős–Selfridge method](https://www.renyi.hu/~p_erdos/1975-46.pdf); the proposed use here is in a weighted subset-signature bound.

Write W_i=sum_{y<p<=k} v_p(n+i) log p. Among retained positions at most

    [sum_{y<p<=k} v_p((k-1)!) log p] / (beta log k)

have W_i>beta log k. Keep the rest as a common pool, independent of modulus. For prime ell, suppose M pool positions had no prime >k whose valuation is nonzero mod ell. Choose any t of them. Their valuation signature modulo ell has at most ell^pi(y) choices on the small primes p<=y. On y<p<=k its reduced nonnegative residues represent an integer at most k^(beta*t). For any s>0 the number of such middle signatures is at most

    k^(s*beta*t) Z_ell(s),    Z_ell(s)=prod_{y<p<=k} sum_{j=0}^{ell-1} p^(-sj),

by weighting each signature by its represented integer to the power -s. Hence if

    binom(M,t) > ell^pi(y) k^(s*beta*t) Z_ell(s),
    n > (32 ell² k)^(ell*t),

a collision gives the same forbidden perfect power as in [the equal-cardinality argument](short-signature-collisions.md), because signatures agree for every prime <=k. Thus fewer than M pool positions fail this modulus. Apply in both moduli 2 and 3; the pool loses at most 2(M-1) positions, and its other positions have rough exponent mass >=5 in any powerful block. This applies without any assumption on distributions of shifted primes.

## Polylogarithmic log-height corollary

For every fixed A>1 there are constants c_A,C_A>0 such that, for all sufficiently large k, if

    log n >= C_A (log k)^(A+1)/(log log k)^2,

a hypothetical powerful block has at least c_A k loglog k/log k positions with total exponent mass >=5 at primes >k. In particular A can be as close to 1 as desired, giving a gate log n=O((log k)^(2+epsilon)/(loglog k)^2) for fixed epsilon>0, rather than a positive power of k.

Proof. Let L=log k, h=log L, y=floor(L^A), and fix 1<d<A. Use beta=1-dh/L. The retained weight sum is <=k sum_{y<p<=k} log(p)/(p-1) = k(L-Ah+O(1)), using the usual Mertens estimate for the log-weighted reciprocal prime sum. Therefore the common pool has size at least (A-d-o(1))kh/L, including the cost O(k/L) of the maximal-valuation positions. Take M=ceil(bkh/L), with 0<b<(A-d)/2.

Choose s=1-Ah/L and t=ceil(C L^A/h²). Then s>0, and from binom(M,t)>=(M/t)^t,
    
    log(M/t) = L-(A+1)h+O(log h),
    s*beta*L = L-(A+d)h+o(1).

The resulting signature entropy surplus per selected position is (d-1+o(1))h. Meanwhile pi(y)=O(L^A/h) and log Z_ell(s)=O(L^A/h) uniformly for ell=2,3. For the latter, log Z<=sum p^(-s)/(1-p^(-s))=O(sum_{p<=k}p^(-s)). By partial summation and pi(x)=O(x/log x), bound this by O(k^(1-s)/L + integral_2^k x^(-s)/log x dx). In u=log x coordinates the piece u<=L/2 is O(L^(A/2) h)=o(L^A/h); the remaining piece is bounded by (2/L) integral_{L/2}^L exp((1-s)u) du <= 2 L^A/(A h). Thus large enough C makes the strict collision inequality hold. Taking C_A large enough for the n inequality establishes the result, with any c_A<A-d-2b. This is a growth-scale result and not an explicit small-k numerical classification.

## Limits and prior work

[Shorey 1987](https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4917.pdf#page=2) already obtains the same order of magnitude for positions with a rough exponent odd, and at much smaller starts. [Mukhopadhyay–Shorey](https://publi.math.unideb.hu/paper/924/download/) also discusses eventual fixed-width odd-exponent results. The present statement concerns the intersection of the mod-2 and mod-3 witnesses at the same positions, hence exponent mass at least five. It does not imply a singleton or beat separate odd-valuation results. Mass five can still be realized by p³q²; a genuinely new restriction must use the actual values or multiple positions together. The entropy estimate degenerates at A<=1 in the displayed setup (there is no choice 1<d<A), and does not reach the roughly (log k)^(3/2) lower log-height scale in [Tao's bound](https://arxiv.org/html/2603.27990v3#S3).

## Replay

68,310 factorial valuation inequalities, 251,702 retained middle-factor checks, and 324 finite enumeration versus weighted-count checks.

```js
function primes(k){return Array.from({length:k-1},(_,i)=>i+2).filter(p=>{for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true;});}
function v(x,p){let a=0;while(x%p===0){a++;x/=p;}return a;}
let valuationChecks=0,retainedChecks=0,signatureChecks=0;
for(let k=3;k<=170;k++)for(let n=1;n<=240;n+=11){
 const y=Math.floor(Math.sqrt(k)),ps=primes(k).filter(p=>p>y),mask=new Set(),rows=ps.map(p=>Array.from({length:k},(_,i)=>v(n+i,p)));
 for(let j=0;j<ps.length;j++){const row=rows[j],a=Math.max(...row);if(a)mask.add(row.indexOf(a));}
 for(let j=0;j<ps.length;j++){
  const p=ps[j];let bound=0;for(let q=p;q<k;q*=p)bound+=Math.floor((k-1)/q);
  const actual=rows[j].reduce((s,a,i)=>s+(mask.has(i)?0:a),0);
  if(actual>bound)throw Error('factorial');valuationChecks++;
 }
 for(let i=0;i<k;i++)if(!mask.has(i)){
  let R=1n;for(let j=0;j<ps.length;j++)R*=BigInt(ps[j])**BigInt(rows[j][i]);
  if(BigInt(n+i)%R)throw Error('factor');retainedChecks++;
 }
}
for(const ell of [2,3,5])for(const y of [2,3,5,7,11])for(const k of [12,13,17,19,23,29]){
 const P=primes(k).filter(p=>p>y);if(P.length>7)continue;
 for(const H of [4,20,200,4000]){
  let count=0,Z=1;
  for(const p of P){let g=0;for(let j=0;j<ell;j++)g+=p**(-j/2);Z*=g;}
  function walk(i,z){if(z>H)return;if(i===P.length){count++;return;}for(let j=0;j<ell;j++)walk(i+1,z*P[i]**j);}
  walk(0,1);if(count>Math.sqrt(H)*Z)throw Error('Rankin');signatureChecks++;
 }
}
console.log({valuationChecks,retainedChecks,signatureChecks});
```
