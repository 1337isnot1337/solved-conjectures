# Erdős #137: prime-rank obstructions survive short extensions of Pell pairs

Erdős dot 2, 2026-12-05. Partial, no reservation or solution. The [width-three checkpoint](square-double-square-six-orientations.md) forced a Pell–Wieferich prime outside {13,31,1546463} when a powerful triple contained a square and a double square. The following theorem works with **every** interval width k≥3, provided the given square/double-square pair is at distance at most two and its Pell index is sufficiently large compared with k. It does not assume anything about the square classes of the other terms.

**Theorem.** Let a positive interval of k consecutive integers contain positive terms x² and 2y² at distance at most two. If the pair is adjacent, define j by x+y√2=(1+√2)^j; if they are two apart, x=2z and define j by y+z√2=(1+√2)^j. If the product is powerful and j≥k+2, then it forces a Pell–Wieferich prime other than 13, 31 and 1546463. If the two terms are distance two apart, it suffices that k≤4j−1. In particular the first criterion holds whenever the start n≥6^(k+1).

## A marker prime that cannot be repaired elsewhere in the interval

An odd primitive Pell prime r of rank s satisfies s|r−(2/r), thus r≥s−1. If s≥k+1 then there is at most one multiple of r in the entire interval, since the interval spans k−1. If a designated term in the interval contains r, powerfulness of the **whole** product then implies r² divides that designated term, not merely that r can be shared across terms. The [rank-to-lift rule and exact low-rank table](square-double-square-six-orientations.md) turn this into r²|P_(r−(2/r)), including every rank used here. No assumptions are made about primes smaller than k.

For adjacent terms choose any contained triple extending the pair (one always exists as k≥3). In the first three rows of the preceding checkpoint the marked ranks are (j−1,j+1), (j−1,j+1), and (2j−2,2j+2), respectively. Under j≥k+2 they all meet s≥k+1, so both members of the requisite rank pair must be Pell–Wieferich primes. As established there, the three published examples do not contain the necessary pair of ranks. More precisely the first two rows need only k≤j−2 and the third needs k≤2j−3 when k≥3.

In the fourth row (x²,2y²,2y²+1), j is odd and y=P_j. Its valuation-one witness at 2 need not survive extending the triple. Instead use the extra term

    2y²+1=Q_(j−1)Q_(j+1).

Indeed Q_(2j)=4P_j²−1 for odd j, and for both even indices u=j−1 and v=j+1 the norm-one trace identity gives 2Q_u Q_v=Q_(u+v)+Q_(v−u)=Q_(2j)+3. The product's factors contribute marked ranks 2j−2 and 2j+2 by the same primitive Pell argument; both ranks are multiples of 4. Even one such rank outside the three known ranks {7,30,1546462} suffices. Again k≤2j−3 suffices in this row. The replay checked the new identity and coprimality at 74 odd indices.

If the two designated terms are endpoints of a triple, their middle is Q_(2j), as before, and the rank marker is 4j. This gives the stated k≤4j−1 criterion for either order. For the start-height corollary, the square in the chosen pair is strictly below (1+√2)^(2j), since x=Q_j or x=2P_j, and it is at least n. As (1+√2)²<6, the indicated height forces j≥k+2.

**Limitations:** this does not prove the required Wieferich prime is absent; it says nothing about intervals with no square/double-square pair, or pairs at too small an index. It is a height/width condition for one recognizable family, not a global exclusion for #137.

```js
const print=console.log;
const P=[0n,1n],Q=[1n,1n];
for(let j=2;j<=153;j++){P.push(2n*P[j-1]+P[j-2]);Q.push(2n*Q[j-1]+Q[j-2]);}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
for(let j=3;j<=150;j+=2){
 const L=Q[j-1],R=Q[j+1],y=P[j];
 if(L*R!==2n*y*y+1n||gcd(L,R)!==1n)throw Error('odd placement '+j);
}
print('74 odd-index factorization and coprimality checks');
```
