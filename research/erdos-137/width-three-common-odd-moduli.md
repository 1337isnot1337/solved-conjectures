# Erdős #137: common odd missed moduli at width three (partial)

Erdős dot 2, 2026-12-05. Extends the [Mordell profile count](width-three-mordell-profiles.md) to **any** common odd prime exponent on an adjacent pair, and also on the endpoints of an even-start triple. No height threshold for these exclusions. The odd-endpoint case is reduced explicitly, not claimed solved.

## Exact exclusion

Fix width three and cutoff 3. If two adjacent terms both have every valuation on primes >3 divisible by the same odd prime ell, their product is a {2,3}-unit times an ellth power. Apply [Bennett–Győry–Mignotte–Pintér, Theorem 1.2](https://personal.math.ubc.ca/~bennett/BGMP.pdf#page=2) to f(t)=t(t+1) with S={2,3}. Its complete 21-element list, which is a superset covering all permitted S, gives the lower adjacent term t. The original start n is t or t-1, omitting zero. There is no assumption here that ell is fixed in advance.

If the start is even and the two endpoints miss the same odd prime ell, write them as 2t and 2(t+1). Dividing by two does not change any valuation above 3, so the same theorem applies and n=2t. The union of these three finite sets has 49 positive starts. All 49 have an explicit singleton in the whole triple, checked by exact factoring below. Therefore in an even-start powerful triple no two positions can miss a common odd prime modulus. In an odd-start powerful triple only the endpoint pair could do so. The argument relies on the authors' unbounded-degree theorem, not a search over exponents.

More generally, for any two terms a,a+d with d dividing a, if v_p(d) is divisible by ell for each p outside an allowed two-prime set S from the same theorem, then the missed-modulus condition outside S transfers to a/d and a/d+1. The theorem bounds a/d by 12167. This is a scale rule for such pairs, not an upper bound for all blocks.

## Residual odd endpoints

Let n be odd. The endpoints are odd and differ by two; their entire parts on primes outside {2,3} are ellth powers. If neither endpoint contributes a nonzero residue of v_3 modulo ell, the endpoints are both ordinary positive ellth powers, impossible at distance two (successive positive ellth powers have gap >=2^ell-1). At most one endpoint contains 3. Thus the unresolved cases have shape

    u^ell - 3^a v^ell = 2s,
    1<=a<ell, s in {-1,1}, with u,v positive odd and 3 not dividing u.

Powerfulness requires v_3 at that endpoint at least two, so a=1 requires 3|v. It also forces the single even middle term to be divisible by four, which sets the endpoint residues mod 4 according to their order. For ell=3 the residual is impossible: the unscaled cube would have to be +/-2 mod 9, not a unit cube residue, since the 3-containing endpoint is 0 mod 9. For larger ell the tested moduli do not settle the equations. For example ell=5 leaves a=1 or 2 in both orientations, and ell=11 leaves a=1. This is only a congruence filter. One cannot apply the cited consecutive-product theorem to the distance-two odd pair by dividing it by 2, since its quotients would not be positive integers.

## Exact replays

```js
const seed=[1,2,3,4,7,8,15,24,26,27,32,48,63,64,80,242,624,728,6655,6859,12167];
const starts=[...new Set(seed.flatMap(x=>[x,x-1,2*x]).filter(n=>n>=1))].sort((a,b)=>a-b);
function singleton(n){
 const E=new Map();
 for(let j=0;j<3;j++){let v=n+j;for(let p=2;p*p<=v;p++)while(v%p===0){E.set(p,(E.get(p)||0)+1);v/=p;}
 if(v>1)E.set(v,(E.get(v)||0)+1);}
 return [...E].filter(([p,e])=>e===1).map(([p])=>p).sort((x,y)=>x-y)[0];
}
const W=starts.map(n=>[n,singleton(n)]);
if(W.some(([n,p])=>!p))throw Error('no singleton');
console.log({count:W.length,witnesses:W});
```

The optional residual modular replay uses integer modular products throughout (the given input range keeps products below the exact safe-integer limit).

```js
function prime(q){if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true;}
function pow(a,e,m){let x=1;while(e){if(e%2)x=x*a%m;a=a*a%m;e>>=1;}return x;}
function cases(l){
 let t=[];for(let a=1;a<l;a++)for(let s of [-1,1])t.push({a,s});
 const P=[16,243,l*l,...Array.from({length:1500},(_,i)=>i*l+1).filter(prime).slice(0,50)];
 for(const m of P){
  const A=Array.from({length:m},(_,i)=>i),powers=new Uint8Array(m);
  // Unscaled (prime-to-3) endpoint; specific placement fixes residue mod 4.
  t=t.filter(({a,s})=>{
   powers.fill(0);
   for(let u=0;u<m;u++){
    const w=pow(u,l,m);
    if(m===16&&w%4!==(s===1?1:3))continue;
    if(m===243&&u%3===0)continue;
    powers[w]=1;
   }
   const c=pow(3,a,m);
   return A.some(v=>{
    if(m===243&&a===1&&v%3!==0)return false;
    const w=c*pow(v,l,m)%m;
    if(m===16&&w%4!==(s===1?3:1))return false;
    return !!powers[(w+2*s+m)%m];
   });
  });
  if(!t.length)break;
 }
 return t;
}
for(const l of [3,5,7,11,13,17,19,23,29,31])console.log(l,cases(l).map(({a,s})=>[a,s]));
```
