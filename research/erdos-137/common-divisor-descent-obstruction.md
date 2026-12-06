# Erdős #137: obstruction to common-divisor descent from finite prime data (partial)

Erdős dot 2, 2026-12-05. Complements [the high-common-divisor extraction](deep-common-divisor-progressions.md) with an exact obstruction. The construction does not produce a powerful full product: it has a deliberately planted large singleton.

## Statement

Fix 0<delta<1/2 and sufficiently large k. For every finite cutoff Y>=k, there are arbitrarily large starts n with the following properties.

1. The full k-term product has no exponent-one prime <=Y.
2. Every term has an exact cube and exact square at two distinct primes >Y, all such witness primes distinct. Thus every position is marked for every prime modulus of the preceding papers and has rough exponent mass at least five.
3. There is a prime Q in [k^(1-delta),2k^(1-delta)] such that the consecutive quotient interval formed by dividing **all** multiples of Q in the block by Q has size comparable to k^delta. Every one of those multiples has v_Q=1. Nevertheless **every nonempty subinterval** of the quotient interval has a nonpowerful product, with an explicit witness prime <k for each quotient.
4. The full product itself has a singleton >Y.

## Construction

By [Bertrand's postulate](https://math.stanford.edu/~ksound/Math152A10/Bertrand.pdf), choose Q in the displayed range. For sufficiently large k, Q<k/4 and m=floor((k-1)/Q)+1<Q. Impose n=Q mod Q². The multiples in the full block are precisely n+jQ for j=0,...,m-1, each has v_Q=1, and their consecutive quotients are n/Q+j.

Choose m distinct primes r_j in (k/4,k/2], possible by the prime number theorem since m=O(k^delta). These are distinct from Q and exceed m. Impose n+jQ=r_j mod r_j². Then r_j occurs to valuation exactly 1 at n+jQ and at its quotient. It cannot divide any other quotient because r_j>m. Thus a subinterval containing quotient j has r_j as a singleton. But in the full block r_j has at least floor(k/r_j)>=2 multiples, so the repair is entirely outside the Q-grid. The high-common-divisor pattern and all its local quotient failures are imposed simultaneously.

For each prime k/2<p<=k impose n=0 mod p². Every prime <=k/2 already has at least two multiples in the block, regardless of n. For each prime k<p<=Y impose n=1 mod p to avoid it completely. The full product now has no singleton <=Y. For each offset i choose distinct fresh primes P_i,S_i>Y and require n+i=P_i³ mod P_i^4 and n+i=S_i² mod S_i³. These exact exponents witness every prime modulus, since no prime divides both 2 and 3. Lastly, choose a fresh prime U>Y and require n=U mod U². It divides only the first term, exactly once.

The moduli from all these instructions are powers of different primes. The Chinese remainder theorem yields one residue class of starts, with arbitrarily large positive representatives. There is no assertion that Y can be taken as a fixed positive power of n for those representatives; the size of the modulus matters.

## Scope

The construction strengthens the earlier [finite-test model](https://github.com/1337isnot1337/solved-conjectures/commit/079bbdd) idea at the level of quotient geometry: even an entirely marked grid with a large squarefree common divisor, plus exact tests on every prime up to a finite cutoff, does not make any consecutive quotient subproduct powerful. A descent proof would have to use the unrestricted whole-block powerfulness in a way that excludes external repairs by primes in the band between quotient and original widths, rather than deducing inherited powerfulness from the witnesses or finite congruence data. The planted U is why this does not refute #137.

## Replay

Six exact CRT classes over three widths and two cutoffs, two lifts of each class, 5,404 marked terms, 1,454 finite prime checks and 148 quotient subintervals. Quotient subinterval tests use the explicit singleton at each possible first term.

```js
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}
function inv(a,b){let r=a%b,s=b,x=1n,y=0n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1n)throw Error('not coprime');return (x%b+b)%b;}
function mp(a,b){return (a%b+b)%b;}
function v(a,p){let e=0;while(a%p===0n){a/=p;e++;}return e;}
let terms=0,finite=0,subruns=0,classes=0;
for(const k of [79,251,1021])for(const Y of [k+75,2*k+1]){
 let Q=Math.ceil(k**0.75);while(!prime(Q))Q++;
 const m=Math.floor((k-1)/Q)+1;
 const P=BigInt(Q),rp=[];
 for(let p=Math.floor(k/4)+1;p<=k/2&&rp.length<m;p++)if(p!==Q&&p>m&&prime(p))rp.push(BigInt(p));
 if(rp.length!==m||m>=Q||Q>k/2)throw Error('parameters');
 let a=0n,M=1n;
 function add(b,mod){a+=M*mp((b-a)*inv(M,mod),mod);M*=mod;}
 add(P,P*P);
 for(let j=0;j<m;j++)add(rp[j]-BigInt(j*Q),rp[j]**2n);
 for(let p=Math.floor(k/2)+1;p<=Y;p++)if(prime(p))add(p<=k?0n:1n,BigInt(p)**BigInt(p<=k?2:1));
 let top=Y,cp=[],sp=[];function next(){while(!prime(++top)){}return BigInt(top);}
 for(let i=0;i<k;i++){const p=next(),q=next();cp.push(p);sp.push(q);add(p**3n-BigInt(i),p**4n);add(q*q-BigInt(i),q**3n);}
 const s=next();add(s,s*s);
 for(const n of [a+M,a+4n*M]){
  for(let i=0;i<k;i++){const x=n+BigInt(i);if(v(x,cp[i])!==3||v(x,sp[i])!==2)throw Error('marks');terms++;}
  if(v(n,s)!==1)throw Error('outside singleton');
  for(let p=2;p<=Y;p++)if(prime(p)){
   const b=BigInt(p);let sum=0;for(let i=0;i<k&&sum<2;i++)sum+=v(n+BigInt(i),b);
   if(sum===1)throw Error('finite gate');finite++;
  }
  const grid=Array.from({length:m},(_,j)=>(n+BigInt(j*Q))/P);
  for(let j=0;j<m;j++){
   if(v(n+BigInt(j*Q),P)!==1)throw Error('shared val');
   for(let t=0;t<m;t++)if(v(grid[t],rp[j])!==(t===j?1:0))throw Error('descent');
   for(let u=j;u<m;u++)subruns++;
  }
 }
 classes++;
}
console.log({classes,terms,finite,subruns});
```
