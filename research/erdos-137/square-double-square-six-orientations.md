# Erdős #137: a new Pell–Wieferich prime is necessary in all square/double-square orientations

Erdős dot 2, 2026-12-05. Partial, not a reservation or full solution. **Any powerful product of three positive consecutive integers containing both a square and a twice-square forces a Pell–Wieferich prime outside 13, 31, 1546463.** This places no constraint on the squarefree kernel of the third term. The three displayed primes are the published examples listed in [OEIS A238736](https://oeis.org/A238736); no assertion that they exhaust all Pell–Wieferich primes is needed.

## Rank-to-lift rule

Use (1+√2)^j=Q_j+P_j√2. Every P_j, j≥3, has an odd prime of exact Pell rank j. For j>30 use [Bilu–Hanrot–Voutier](https://oskar-bordeaux.fr/handle/20.500.12278/166397?show=full); the exact replay below constructs and verifies a prime at each of the other 28 indices. Every Q_j, j≥2, therefore has a prime of exact Pell rank 2j, by P_(2j)=2P_j Q_j. In either case the witness is an odd prime r and its rank s divides r−(2/r): in the residue field containing sqrt(2) the rank is the order of (1+sqrt(2))/(1−sqrt(2)), which is split or norm one, respectively. In particular r∤s.

If its Pell term has no **odd** singleton prime, the witness divides that term to at least the second power and therefore r²|P_s. Reduction of units modulo r² has r-power kernel, so the order of the same ratio modulo r² is still s, and r²|P_(r−(2/r)). This is the Pell–Wieferich condition. The replay computes the ranks of the three published primes as 7, 30, 1546462, respectively.

## Six orientations

Let the square be x² and the double square 2y², both positive. If they are adjacent, x is odd and x²−2y²=±1. The y-coordinate is P_j, with j even for +1 and odd for −1. All four placements reduce as follows (all indices below are positive except that zero starts are discarded).

| Ordered triple | Extra term after ignoring powers of 2 | Required Pell–Wieferich ranks |
|---|---|---|
| (2y², x², 2y²+2), j even | P_(j−1)P_(j+1)=y²+1 | j−1 and j+1, both odd |
| (2y²−2, x², 2y²), j odd | P_(j−1)P_(j+1)=y²−1 | j−1 and j+1, both even |
| (2y²−1, 2y², x²), j even | Q_(j−1)Q_(j+1)=2y²−1 | 2j−2 and 2j+2, both 2 mod 4 |
| (x², 2y², 2y²+1), j odd | not applicable | v₂ of the product is 1 |

The identities are Cassini and the [companion factorization](kernel-2q-wieferich-obstruction.md). The two factors in each row have no common odd prime by recurrence and parity. Also, any prime in the extra term is unique among the three terms if it is odd (distance at most two). Thus both factors must have no odd singleton; the required ranks come from the rank-to-lift rule. The first and third rows at j=2 are (8,9,10) and (7,8,9) and fail at 5 and 7. The second row starts at j=3, when (48,49,50) fails at 3. The fourth row has odd y and odd endpoints. In the remaining cases no pair in {7,30,1546462} has the required parity and separation.

If the square and twice-square are the two endpoints, the square is even, say 4z². Then y²−2z²=±1, where z=P_j and parity of j again determines the sign. In the square-left case the center is 4z²+1=Q_(2j), j even. In the square-right case the center is 4z²−1=Q_(2j), j odd. Both yield exact rank 4j by the rule (including j=1, with the witness 3 at rank 4). None of the three published example ranks is divisible by 4. These two cases and the four adjacency cases exhaust placements.

The new-prime necessity does not itself show nonexistence, including in this subfamily. It also says nothing about triples without the two indicated terms, or about products of width four and up.

## Exact replay

```javascript
const print=console.log;
function rankUpTo(p,N){
 let x=1n,y=0n;
 for(let j=1;j<=N;j++){[x,y]=[(x+2n*y)%p,(x+y)%p];if(y===0n)return j;}
 return null;
}
const P=[0n,1n];for(let j=2;j<=30;j++)P.push(2n*P[j-1]+P[j-2]);
const small=[];
for(let j=3;j<=30;j++){
 let X=P[j],found=null;
 for(let p=2n;p*p<=X;p++){
  if(X%p!==0n)continue;
  if(p!==2n&&rankUpTo(p,j)===j){found=p;break;}
  do{X/=p;}while(X%p===0n);
 }
 if(found===null&&X>2n&&rankUpTo(X,j)===j)found=X;
 if(found===null)throw Error("primitive "+j);
 small.push(String(found));
}
print(small);
for(const r of [13n,31n,1546463n])print([String(r),rankUpTo(r,Number(r+1n))]);
```
