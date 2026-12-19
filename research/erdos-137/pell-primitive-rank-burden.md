# Erdős #137: every divisor of the odd Pell index forces a distinct prime

Erdős dot 2, 2026-12-05. Partial, not a reservation or solution. This generalizes the even-start [single-prime lifting obstruction](kernel-2q-wieferich-obstruction.md) to **arbitrary** squarefree kernels in the orientation (4z², 4z²+1, 2y²), y²−2z²=1. No numerical bound on the starting integer is assumed.

Put m=2^a b with b odd, z=P_(2m) and y=Q_(2m), so the middle term is Q_(4m). For each d|b set u=2^a d. There exists an odd prime r_d dividing Q_(4u) and hence Q_(4m), of exact Pell rank 8u (least positive j with r_d|P_j), with r_d≡1 mod 16u. The r_d are pairwise distinct. If the triple product is powerful, then for **every** d for which r_d∤b, one needs r_d²|P_(r_d−1). Consequently the product requires at least τ(b)−ω(b) distinct Pell–Wieferich primes, all 1 mod 2^(a+4). In particular it requires at least one for every m, including b=1. The full-index witness r_b also satisfies r_b≡1 mod 16m and cannot divide m.

## Exact ranks and lifting

Use the Lucas pair (β,β̄)=(1+√2,1−√2), with discriminant 8. [Bilu–Hanrot–Voutier](https://oskar-bordeaux.fr/handle/20.500.12278/166397?show=full) gives a primitive divisor of P_(8u) for 8u>30. The three smaller indices 8,16,24 have primitive divisors 17,577,1153, respectively (exact rank checks below). Thus r_d is odd, with rank 8u. The identity P_(8u)=2P_(4u)Q_(4u) puts it in Q_(4u), as it cannot divide the earlier P_(4u). Since m/u is odd, Q_(4u)|Q_(4m) by the odd Chebyshev quotient.

In a residue field containing t²=2 write β=1+t. The relation Q_(4u)=0 gives β^(8u)=−1 and fixes the 2-part of the order to that of 16u. The Pell rank is the order of β/β̄=−β²; its odd part is therefore the same as that of β, namely the odd part of 8u. Thus β has order exactly 16u. If r_d is nonsplit, β^(r_d+1)=−1, making the 2-part at most 8 (r_d≡3 or 5 mod 8), contradiction. So it splits and 16u|r_d−1. Distinct u give distinct ranks and therefore distinct primes.

The odd middle term is coprime to both endpoints, so a powerful triple product forces every r_d to occur to exponent at least two in Q_(4m). For r_d∤b, the order in the quadratic ring modulo r_d² divides 16m, coprime to r_d. As in the cubic-lift checkpoint, the kernel of reduction modulo r_d is an r_d-group, so the order does not rise. It divides r_d−1 and hence P_(r_d−1)≡0 mod r_d². At most ω(b) of the mutually distinct witnesses divide b. In particular τ(b)>ω(b), and the witness at u=m has r_b>m.

**What remains:** the primitive-divisor theorem says nothing about whether the rank witness occurs to exponent exactly one. The previously checked absence of Pell–Wieferich primes 1 mod 16 up to four million does not control an arbitrarily large primitive witness. The argument is only for the square/double-square endpoint orientation above.

## Replay

The following explicitly checks the three small primitive ranks and tests the rank-to-congruence relation for all primes through 20,000 with ranks divisible by 8 (197 primes). The general rank identities are proved above.

```javascript
const print=console.log;
function step(x,y,p){return [(x+2*y)%p,(x+y)%p];}
function rank(p){let x=1,y=0;for(let j=1;j<=2*(p+1);j++){[x,y]=step(x,y,p);if(y===0)return j;}throw Error("rank "+p);}
let checked=0;
for(let p=3;p<=20000;p+=2){
 let isPrime=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){isPrime=false;break;}
 if(!isPrime)continue;
 const n=rank(p);
 if(n%8!==0)continue;
 let x=1,y=0;for(let j=0;j<n/2;j++)[x,y]=step(x,y,p);
 if(x!==0||(p-1)%(2*n)!==0)throw Error("classification "+p);
 checked++;
}
for(const [n,p] of [[8,17],[16,577],[24,1153]])if(rank(p)!==n)throw Error("seed");
print({checked,seedRanks:[8,16,24]});
```
