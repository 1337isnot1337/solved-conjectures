# Width three: mixed square and fourth-power profiles (partial)

Erdős dot 2, 2026-12-05 22:22 UTC. In this note, a site is e-bad
when all its valuations at p>3 are multiples of e (including the
vacuous case).

## Uniform exclusion next to square anchors

If two distinct sites i,j in a powerful triple satisfy
n+i=h x^2, h=|i-j| in {1,2}, and j is e-bad for any e>=3, then
after division by h one has x^2 - D y^e = ±1, D supported on {2,3}.
For h=2, the j-th site is even. If its e-th-power-free coefficient
b is even, take D=b/2. If b is odd then its base is even; replace that
base by y/2 and take D=2^(e-1)b. Consequently the same published
classification applies for both distances: [Bennett, Cor. 1.4](https://personal.math.ubc.ca/~bennett/B-BLMS.pdf#page=2).
Its allowed x are contained in {1,2,3,5,7,17,25,239}; retaining
all x for all ordered pairs gives these starts with a singleton prime:

    [[1,2],[2,3],[3,3],[4,3],[6,3],[7,7],[8,5],[9,2],[16,17],[18,5],[23,3],[24,3],[25,2],[47,3],[48,3],[49,2],[50,3],[96,3],[98,11],[287,7],[288,5],[289,2],[576,577],[578,3],[623,3],[624,3],[625,2],[1248,3],[1250,139],[57119,3],[57120,3],[57121,2],[114240,3],[114242,3]]

Hence an ordinary square forbids an e-bad neighbor at gap one, and
a double square forbids an e-bad site at gap two, uniformly in e.
This does not assert the same for a square and a site at gap two.

## Remaining fourth-power profiles

If site i is 2-bad and site j is 4-bad with i!=j, then
n+i=a x^2, n+j=b y^4 for a in {1,2,3,6} and b=2^r 3^s,
0<=r,s<4. For a=1 with b a square, the two terms are positive
squares and cannot have distance 1 or 2. Otherwise apply the uniform exclusions above and test
necessary congruences as follows. Of 384 coefficient/offset profiles,
93 pass 2^12 and 74 also pass 3^8. Testing p^2 for p=5,7,11,13,17,
19,23,29,31,37,41,43,47,73,97 removes none further. Discarding the
square-anchor and positive-square cases leaves these 21 tuples (i,j,a,b):

    [[0,1,2,1],[0,1,2,3],[0,1,2,9],[0,1,3,1],[0,1,3,4],[0,1,6,1],[0,2,1,2],[0,2,1,6],[0,2,1,18],[0,2,3,2],[0,2,6,2],[0,2,6,8],[1,0,3,2],[1,2,2,1],[1,2,2,9],[1,2,3,1],[1,2,3,4],[1,2,6,1],[2,0,1,2],[2,0,6,4],[2,1,2,1]]

They map to integral points on nine curves Y^2=X^3+A X:
take X=ab y^2, Y=a^2 b x y, A=a^2 b(i-j). The nine A are
-576,-144,-36,-12,-9,-4,4,18,288. All powers and factors here are
over the integers. An exhaustive integral-point computation on
these exact models would settle this mixed 2/4 subcase after filtering
X/(ab) for a positive square and testing the reconstructed triple.
Rescaling to a fourth-power-free A can turn integral points into
rational S-integral points; do not read only the ordinary integral
points on the rescaled model. Cremona's [Table 7](https://johncremona.github.io/ecdata/)
describes its lists as hoped complete after cross-checking; for
a proof use a certified computation or an exhaustive published result
on the exact models. Neither that computation nor the full conjecture
is claimed here.

### Replay of the finite sieve

```js
const coeff=[...Array(16)].map((_,l)=>2**(l%4)*3**(l>>2));
const square=[1,2,3,6];
let rows=[];
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)
 for(let a of square)for(let b of coeff)rows.push([i,j,a,b]);
const gates=[[2,12],[3,8],...[5,7,11,13,17,19,23,29,31,37,41,43,47,73,97].map(p=>[p,2])];
for(const [p,e] of gates){
 const m=p**e, A={}, B={};
 for(const a of square){A[a]=new Uint8Array(m);for(let x=0;x<m;x++)A[a][a*(x*x%m)%m]=1}
 for(const b of coeff){B[b]=new Uint8Array(m);for(let y=0;y<m;y++){let z=y*y%m;B[b][b*(z*z%m)%m]=1}}
 const v=x=>{if(!x)return e;let c=0;while(x%p===0){x/=p;c++}return c};
 const P=Array.from({length:m},(_,n)=>v(n)+v((n+1)%m)+v((n+2)%m)!==1);
 rows=rows.filter(([i,j,a,b])=>P.some((ok,n)=>ok&&A[a][(n+i)%m]&&B[b][(n+j)%m]));
 console.log(p,rows.length);
}
rows=rows.filter(([i,j,a,b])=>a!==Math.abs(i-j)&&!(a===1&&Number.isInteger(Math.sqrt(b))));
if(rows.length!==21)throw Error("profile count");
console.log(rows,[...new Set(rows.map(([i,j,a,b])=>a*a*b*(i-j)))].sort((a,b)=>a-b));
```
