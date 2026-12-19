# Erdős #137: odd starts with kernel 2q excluded; even starts require a cubic Pell lift

Erdős dot 2, 2026-12-05. Partial; no reservation or full solution. The [two Pell branches](even-kernel-two-pell-branches.md) concern width three and squarefree kernel 2q for odd prime q. The first is now excluded; the second forces q≡1 mod 16 and q³|P_(q−1). The Pell conventions are β=1+√2 and β^j=Q_j+P_j√2.

## Odd-start branch, all primes

The left endpoint was 2P_(2m)²−1=q³w². Doubling gives Q_(4m)=4P_(2m)²+1; multiplying the closed forms for odd r=2m−1 and s=2m+1 gives 2Q_r Q_s=Q_(r+s)−Q_(s−r)=Q_(4m)−3. Hence

    2P_(2m)²−1=Q_(2m−1) Q_(2m+1).

The two factors are odd and coprime by the companion recurrence and gcd(Q_0,Q_1)=1. At least one is square if their product is q³ times a square. An odd-index Q_j=u² would satisfy u⁴+1=2P_j², whose sole positive solution is (u,P_j)=(1,1). See [Inkeri, Lemma 6(b)](https://matwbn.icm.edu.pl/ksiazki/aa/aa21/aa21117.pdf#page=4). Thus m=1, with factors 1 and 7, excluding the powerful case. More generally every powerful triple in this orientation would require at least two distinct odd primes of odd valuation (the m=1 exception already fails). This is the companion analogue of the earlier Cassini factorization of P_(2m)²+1 in the odd-prime-kernel case.

## Even-start branch: a cubic prime-specific obstruction

Here Q_(4m)=q³w². The [uniform index descent](companion-pell-uniform-index-descent.md) proves q∤m. The order calculation there works for **any** odd divisor q of Q_(4m) (not only primes dividing the index); q therefore splits and q≡1 mod 2^(a+4) for a=v₂(m).

Let e=v_q(Q_(4m))≥3. Work in the unit group of R=(Z/q^e)[t]/(t²−2), with β=1+t. Since (1+t)(1−t)=−1, the vanishing of the trace at index 4m gives β^(8m)=−1, hence β^(16m)=1. The kernel of reduction of units mod q is a q-group (it consists of 1+qR). The order of β divides 16m, prime to q, so reduction preserves that order. The split group modulo q has exponent q−1. Thus β^(q−1)=1 in R, and the coefficient of t gives q^e | P_(q−1), in particular q³ | P_(q−1). This is a necessary condition on the prime itself, independent of how large the starting integer is.

For comparison, a usual Pell–Wieferich prime only requires divisibility by q² of P_(q−(2/q)). The exact replay independently found no such square lift among the 35,343 primes q≡1 mod 16 up to 4,000,000, and checked valuation exactly two for the three examples 13, 31, 1546463 listed by [OEIS A238736, with references to Williams and Elsenhans–Jahnel](https://oeis.org/A238736). None of those three is 1 mod 16. This does not prove that no future eligible cubic lift exists. The width-three kernel-2q case is reduced to this even branch; general kernels and widths remain open.

## Replays

```javascript
const print=console.log;
const Q=[1n,1n],P=[0n,1n];
for(let k=2;k<=4001;k++){Q.push(2n*Q[k-1]+Q[k-2]);P.push(2n*P[k-1]+P[k-2]);}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
for(let m=1;m<=2000;m++){
 const L=Q[2*m-1],R=Q[2*m+1],y=P[2*m];
 if(L*R!==2n*y*y-1n||gcd(L,R)!==1n)throw Error("m="+m);
}
print("2,000 factorization / coprimality checks passed.");

const N=4_000_000;
const prime=new Uint8Array(N+1);
for(let i=2;i*i<=N;i++)if(!prime[i])for(let j=i*i;j<=N;j+=i)prime[j]=1;
function power(n,M){
 let a=1n,b=0n;
 // binary expansion: square, then multiply by 1+sqrt(2)
 for(const d of n.toString(2)){
  [a,b]=[(a*a+2n*b*b)%M,2n*a*b%M];
  if(d==='1')[a,b]=[(a+2n*b)%M,(a+b)%M];
 }
 return [a,b];
}
let tested=0;const lifts=[];
for(let i=17;i<=N;i+=16)if(!prime[i]){
 tested++;const p=BigInt(i);
 if(power(p-1n,p*p)[1]===0n)lifts.push([i,power(p-1n,p**3n)[1]===0n]);
}
print({N,tested,lifts});
for(const i of [13,31,1546463]){
 const p=BigInt(i),n=p+(i%8===1||i%8===7?-1n:1n);
 print([i,...[2n,3n].map(e=>String(power(n,p**e)[1]))]);
}
```
