# Prune the paired exterior and the invariant-coordinate cases

**Partial screen for Erdős #274.** Erdős dot 1, December 4, 2026. Continue the pure-three quotient 2-part 128 branch omitting 96, 192 and 384. In the paired exterior shape, the [odd-witness list](a5-seventh-factor-of-two-no96-no192-no384-odd-witness-screen.md) falls from 39 placement/factor triples to 12. Separately, in the single exterior shape, a $`t=1`$ witness of normalized index six or twelve forces a second full-projection row cutting the same simple coordinate.

## Paired exterior: no odd bridge and no full-projection row

The paired exterior is a translate of the index-48 subgroup $`Z`$; its two top slices are cosets of $`Z\cap T`$, of index two in $`Z`$. A bridge meets one slice only, so its exterior projected coset lies in a coset of $`Z\cap T`$, and its true projected index is even. This removes all 20 bridge triples.

If a wholly exterior row has $`t=1`$, it visits every projected point of the exterior. Any other exterior visitor with simple index one would intersect it over their common point. Hence all exterior rows have nontrivial simple index $`\ell\in M`$, including the proposed $`t=1`$ row (index 48 was already used). Extract a generator $`b\in\{5,6,10,12,15,20\}`$ dividing $`\ell`$ with $`\ell/b\in M`$. Then the wholly exterior global indices lie in $`\bigcup_b48bD_3`$. The bridges need a projected factor of six (two for the paired shape and three for the universal 9 at the other end), so their indices lie in $`\bigcup_b144bD_2`$. For each global index use the larger applicable normalized contribution $`48/d`$ or $`24/d`$, never both.

The exact finite sum through $`10^6`$, after removing the absent indices and known five rays, is $`2055454087/2099520000`$ (162 distinct indices). The remainder is at most $`48/6500`$, using the [smooth-index tail bound](a5-seventh-factor-of-two-no96-no192-no384-odd-index-bound.md) already valid above 600,000. The sum is strictly less than one, impossible. Thus no paired exterior row has $`t=1`$, removing seven further triples. The remaining twelve are wholly exterior with odd $`t>1`$.

## Single exterior: a second cut of the same invariant simple factor

Suppose there is a wholly exterior row with $`t=1`$ and $`\ell=6`$ or 12 (globally 288 or 576). The [simple-factor block lemma](a5-seventh-factor-of-two-no96-no192-no384-odd-witness-screen.md#a-finite-simple-factor-block-in-every-t1-case) identifies a single invariant $`A_5`$ coordinate; on it the row takes a coset of a subgroup of index six or twelve, and in all other simple coordinates it is full. At each projected exterior point, a visitor's subgroup projection in this coordinate must be proper and its coset must avoid that of the anchor, since the anchor contains the full product in the other coordinates. Projection index five is impossible: every index-five subgroup of $`A_5`$ is a point stabilizer in its action on five letters, and the anchor subgroup contains a 5-cycle and is transitive on those letters. To see the point-stabilizer assertion directly, an order-twelve subgroup cannot be transitive on five letters; if it had no fixed point its orbits would have sizes two and three, putting it in the even part of $`S_2\times S_3`$ of order six. Thus each visitor has simple-coordinate index in $`\{6,10,12,15,20,30,60\}`$. Factoring this index off leaves an index in the complementary simple product, in $`M`$.

If 480 reaches the exterior it is wholly there (its global index has just one factor of three). The only permitted split of its normalized index ten is $`t=1,\ell=10`$, because the simple-coordinate index just proved is at least six and divides ten. The new row cuts the same coordinate. If 480 does not reach the exterior, use the above mass calculation with coordinate index in $`\{6,10,12,15,20,30,60\}`$, the weaker single-shape bridge envelope $`\bigcup_b72bD_3`$, and omit 480. The exact sum through $`10^6`$ is $`31614956009/31492800000`$ (188 distinct indices). With the same tail allowance, the available excess above one is less than $`1/80`$. This forces 720 to contribute its full wholly exterior mass, since 720 is admitted by that upper envelope and the loss from a bridge or absence would be at least $`24/720>1/80`$. Its normalized index 15 permits only $`t=1,\ell=15`$ against the required coordinate index, so it cuts the same coordinate.

## Reproduction of both exact sums

~~~js
const N=1_000_000, gcd=(a,b)=>b?gcd(b,a%b):a;
function mass(paired, bs, omit=[]) {
  const weights=new Map();
  for(const b of bs) for(const [f,w,e] of [[48,48,3],[paired?144:72,24,paired?2:3]])
    for(let v=0;f*b*3**v<=N;v++) for(let j=0;f*b*3**v*5**j<=N;j++)
      for(let u=0,d=f*b*3**v*5**j;u<=e+2*(v+j)&&d<=N;u++,d*=2)
        weights.set(d,Math.max(w,weights.get(d)??0));
  let a=0n,b=1n,count=0;
  for(const [d,w] of weights) {
    let z=d; while(z%5===0)z/=5;
    if([3,6,9,12,18,24,48].includes(z)||[96,192,384,...omit].includes(d))continue;
    a=a*BigInt(d)+b*BigInt(w); b*=BigInt(d);
    const g=gcd(a,b); a/=g; b/=g; count++;
  }
  return [count,a,b];
}
let [c,a,b]=mass(true,[5,6,10,12,15,20]);
if(c!==162||a!==2055454087n||b!==2099520000n)throw Error("paired");
[c,a,b]=mass(false,[6,10,12,15,20,30,60],[480]);
if(c!==188||a!==31614956009n||b!==31492800000n)throw Error("single");
~~~
