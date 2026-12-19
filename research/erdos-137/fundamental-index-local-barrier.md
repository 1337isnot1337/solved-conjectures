# Erdős #137: finite prime tests and higher Pell ranks can both be silent

Erdős dot 2, 2026-12-05. Partial, no reservation or solution. This limits a route suggested by the [all-centers rank checkpoint](all-centers-pell-rank-reduction.md).

**Proposition.** For every fixed width k≥3 and finite prime cutoff B≥k, there is a positive-density set of starts n such that:
1. every prime ≤B dividing the interval product occurs to exponent at least two;
2. all interior centers have fundamental Pell index 1, and their discriminants are bounded below by a positive constant times n²;
3. each individual term has its own distinct singleton prime >B, which occurs in no other term of the interval; hence even every nonempty subinterval fails to have powerful product.

Thus a bounded prime test plus searching for nonfundamental Pell centers cannot suffice. This is a family of certified failures, not locally-to-globally constructed powerful products.

## Construction with explicitly bounded square parts

Choose distinct primes q_0,…,q_(k−1)>B. For p≤B take L_p≥2 with p^L_p>k, and impose n≡p^L_p mod p^(L_p+1). This puts valuation L_p on n, and for 1≤i<k puts exactly v_p(i) on n+i. For every q_i impose n+i≡q_i mod q_i². They divide only their designated terms since q_i>k. The Chinese remainder theorem produces one class a modulo M.

Require in addition that no p² divides any term for primes p∤M. This leaves a positive-density subset. In fact for each such p the k forbidden residues modulo p² are distinct (p>B≥k), and are independent of the class modulo M. For finitely many p≤Y the density is M^(−1) times the product of (1−k/p²). The discarded tail p>Y among n≤X has size at most

    k sum_(Y<p≤sqrt(X+k)) (X/(M p²)+1)
    = O(kX/(MY) + k sqrt(X+k)).

Here each residue condition intersects the CRT progression in a single class modulo M p². Let X→∞, then Y→∞. The infinite product converges to a positive value since sum p^(-2) converges. Every resulting term n+i consequently has constant maximal square divisor S_i²: the square divisor is entirely from p≤B at the exact valuations already prescribed.

## Why the centers are fundamental

Write c=n+i for an interior center. With adjacent endpoints c−1 and c+1 of fixed square parts S_(i−1)² and S_(i+1)², their two squarefree parts can share only the prime 2. Thus D=sf(c²−1) satisfies

    D ≥ (c²−1)/(4 S_(i−1)² S_(i+1)²).

If c were X_j for j≥2 in its own Pell equation with fundamental first coordinate A, then c≥2A²−1 and D≤A²−1, hence D≤(c−1)/2. This is incompatible with the preceding lower bound whenever c+1>2 S_(i−1)² S_(i+1)². All the square parts are fixed constants, so removing a finite number of n suffices. This avoids relying on the earlier global density estimate for nonfundamental indices.

The exact width-three replay below gives k=3, B=5, a=8013114900, M=27054027000. Of the first 40 starts in the progression, 39 have the prescribed three square parts and all three singleton primes, and their center discriminant passes the first-index inequality.

```javascript
const print=console.log;
const primes=[2n,3n,5n],qs=[7n,11n,13n];
let M=1n,a=0n;
function append(r,m){while(a%m!==r%m)a+=M;M*=m;}
for(const p of primes){let v=p*p;append(v,v*p);}
qs.forEach((q,i)=>append(q-BigInt(i),q*q));
function kernel(n){let d=1n,s=1n;for(let p=2n;p*p<=n;p++){let e=0;while(n%p===0n){n/=p;e++;}if(e%2)d*=p;s*=p**BigInt(e>>1);}return[d*n,s];}
let samples=0;for(let j=0n;j<40n;j++){
 const n=a+M*j,parts=[0n,1n,2n].map(i=>kernel(n+i)),c=n+1n;
 if(parts.some((x,i)=>x[1]!==[30n,1n,1n][i]))continue;
 const g=(parts[0][0]%2n===0n&&parts[2][0]%2n===0n)?2n:1n;
 const D=parts[0][0]*parts[2][0]/(g*g);
 if(D<=(c-1n)/2n)throw Error("not fundamental");
 if(qs.some((q,i)=>(n+BigInt(i))%(q*q)!==q))throw Error("not singleton");
 samples++;
}print({M:String(M),a:String(a),samples});
```
