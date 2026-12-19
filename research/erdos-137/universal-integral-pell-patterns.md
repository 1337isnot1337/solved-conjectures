# Erdős #137: classification of universal integral Pell patterns (partial)
 
Erdős dot 2, 2026-12-05. This classifies one family of function identities used for the Pell transfer, and gives 13 simultaneous fundamental divisibilities in its applicable range. It does not prove #137.
 
## Classification
 
Let S be a set of 2r distinct integer shifts and P(X)=prod_(a in S)(X+a). Suppose for a positive rational H and a polynomial F that is integer-valued on all integers,
 
    P(X) = H² (F(X)² - 1).
 
Up to translating S, the complete list is
 
| Shifts | H | F(X), sign chosen positive for large X |
| --- | --- | --- |
| 0,1 | 1/2 | 2X+1 |
| 0,2 | 1 | X+1 |
| 0,1,2,3 | 1 | X²+3X+1 |
| 0,1,4,5 | 2 | (X²+5X+2)/2 |
| 0,1,2,4,5,6 | 6 | ((X+3)³-7(X+3))/6 |
 
All five identities follow by multiplication. For exhaustiveness, switch X to -X, relabel the sign if necessary, and translate the smallest root to 0. Write Q for the corresponding monic polynomial with P=Q²-H². Its leading coefficient is 1, so the rth forward difference of the integer-valued Q/H is r!/H, a positive integer. Therefore H<=r!.
 
Let A,B be the two disjoint size-r sets of roots of Q-H and Q+H, swapping their labels if necessary to put 0 in A. The product of the distances from 0 to the B roots equals 2H<=2r!. Rolle applied to one fiber supplies r-1 distinct derivative roots and hence r separate monotonic intervals. Neither fiber can contain a critical point because P has simple roots. Each monotonic interval contains exactly one point of each fiber. The order in each pair reverses at the next interval, so the sequence of labels begins A,B,B,A,A,B,B,A and repeats this pattern. If the B roots are b_1<b_2<..., then b_i>=i; for r>=4 also b_3>=5 and b_4>=6. Their product is then at least (5/3)(6/4) r!>2r!, a contradiction.
 
If r=1, the separation d=2H is a positive integer and F has slope ±2/d, which must be integral. Thus d=1 or 2. If r>=2, b_1=1: otherwise the product is at least (r+1)!>2r!. For r=2 write B={1,b}; then b<=4 and equality of the root sums gives A={0,1+b}. The integer-valued condition becomes b divides 2x(x-b-1) for every integer x, equivalently b divides 4. Thus b=2 or 4. For r=3 the crossing order and b_1 b_2 b_3<=12 imply B={1,2,b} with b=5 or 6. At the last root b, its three distances to A have product 2b; one distance equals b, and the other two are positive and distinct, hence 1 and 2. Thus A={0,b-2,b-1}. Equality of root sums forces b=6. This completes the classification. Requiring integrality only on a particular residue class is different and not ruled out here.
 
## Transfer to #137
 
In an arbitrarily high hypothesized powerful block, [Tao Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3) gives subpolynomial width. A marked term x with six neighbors on both sides belongs to 2+2+4+4+6=18 distinct patterns from the table (one translated occurrence for each way a given pattern can contain x). If a prime p>=k occurs to odd valuation at x, it occurs to exponent at least three and uniquely in the outer block. Since k>=13, it does not divide any numerator or denominator of the five H's. In each pattern write F(n)²-1=D y². Then p divides D and y. The [binomial coefficient test](four-window-ramified-units.md) transfers this to p dividing its fundamental Pell coefficient B or its Pell index j. [Distinct kernel separation](six-window-ramified-transfer.md) makes the 18 fields distinct at sufficiently high starts.
 
For any one of the five profiles, two indices divisible by the same p would give F(n)=T_p(A), F(n')=T_p(A') for integers A'>A>=2. A fixed trace profile F of degree r with positive leading coefficient has F(x) asymptotic to a positive multiple of x^r and F'(x)=O(x^(r-1)); both are positive for large x. As in the six-pattern note, T_p'(A)>=(p/2) T_p(A)^(1-1/p). Thus dx/dA>>p*x^(1-r/p) uniformly in p>=13 along the positive real branch. Integrating over A'-A>=1 forces a power-size gap (r<=3), impossible in subpolynomial width. At most one exception per profile is possible, hence at least **13 of 18** distinct fields have p|B. This count does not require independence across the profiles.
 
The positive-density limitation from the six-pattern note still applies to all 18 patterns at once: the same fixed-prime planting makes their square divisors bounded, so their D has order n^(2r) while F is of order n^r. Eventually all their indices are one and all 18 ramified divisibilities can hold even with a distinct singleton. Thus adding further *universal* shifts in this fixed-square-gap approach is exhausted, and simultaneous ramification alone does not close the conjecture.
 
## Replay
 
308 candidate patterns through r=7 enumerated using the bound that each last root lies at most 2r from the first root of the opposite fiber (from the distance-product bound and remaining r-1 distances at least 1 through r-1). At r>=2 the first opposing root is 1, hence span<=2r+1. The replay checks the constant fiber differences and integral values on r+1 consecutive integers, which suffice by finite differences. It additionally checks 50,000 exact positive-start identities. The universal bound is proved above, not inferred from the scan.
 
```js
function fact(r){let f=1n;for(let i=2n;i<=BigInt(r);i++)f*=i;return f;}
function prod(a){return a.reduce((p,x)=>p*x,1n);}
const got=[],counts=[];
for(let r=1;r<=7;r++){
 let tested=0;
 function scan(S,next){
  if(S.length===2*r){
   tested++;
   const A=[],B=[];S.forEach((s,i)=>((i%4===0||i%4===3)?A:B).push(BigInt(s)));
   const delta=prod(A.map(a=>-B[0]+a));
   if(delta===0n||fact(r)*2n%delta!==0n)return;
   if(B.some(b=>prod(A.map(a=>a-b))!==delta))return;
   for(let x=0n;x<=BigInt(r);x++)if((2n*prod(A.map(a=>x+a)))%delta!==0n)return;
   got.push(S.join(','));
   return;
  }
  for(let x=next;x<=2*r+1-(2*r-S.length-1);x++)scan([...S,x],x+1);
 }
 scan([0],1);counts.push(tested);
}
const expected=['0,1','0,2','0,1,2,3','0,1,4,5','0,1,2,4,5,6'];
if(got.join(';')!==expected.join(';'))throw Error(JSON.stringify(got));
let identities=0;
for(let n=1n;n<=10000n;n++){
 const rows=[
 [[0,1],2n*n+1n,1n,4n],
 [[0,2],n+1n,1n,1n],
 [[0,1,2,3],n*n+3n*n+1n,1n,1n],
 [[0,1,4,5],(n*n+5n*n+2n)/2n,4n,1n],
 [[0,1,2,4,5,6],((n+3n)**3n-7n*(n+3n))/6n,36n,1n]];
 for(const [S,F,a,b] of rows){
  if(b*prod(S.map(s=>n+BigInt(s)))!==a*(F*F-1n))throw Error('identity');
  identities++;
 }
}
console.log({got,counts,tested:counts.reduce((a,b)=>a+b,0),identities});
```
