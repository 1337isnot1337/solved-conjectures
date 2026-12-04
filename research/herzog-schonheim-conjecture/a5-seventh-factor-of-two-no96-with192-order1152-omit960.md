# Primitive 192 excludes 960 and forces 72 at order 1152

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three quotient 2-part 128 branch with 96 absent, 192 present and odd-radical quotient $`B`$ of order 1152, the entire positive 192-times-five ray is absent (in particular index 960). If the 9 row projects at index three, 72 must occur and F36 is absent. Also 144, if it occurs with this projection of 9, is wholly in $`X`$.

## A quarter capacity bound

Let $`Z/O`$ be the exterior projection of order 24. The universal 192 row has true local index four and a primitive degree-four action: the [imprimitive construction](a5-seventh-factor-of-two-no96-with192-odd-radical.md) gives exterior quotient order eight, not 24. The primitive action is unchanged in $`Z/O`$, since the 192 subgroup contains $`O`$ by oddness. Hence the projected 192 coset meets both halves of every index-two subgroup of $`Z/O`$: otherwise its stabilizer would lie in that subgroup, giving a two-block system. It is universal over its projected mask, so **no exterior visitor can have projected index two in $`Z/O`$**. Every exterior visitor has an even projected index, because the true even index forced by 192 has its two-part in $`Z/O`$.

If any # Primitive 192 excludes 960 and forces 72 at order 1152

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three quotient 2-part 128 branch with 96 absent, 192 present and odd-radical quotient $`B`$ of order 1152, the entire positive 192-times-five ray is absent (in particular index 960). If the 9 row projects at index three, 72 must occur and F36 is absent. Also 144, if it occurs with this projection of 9, is wholly in $`X`$.

## A quarter capacity bound

Let $`Z/O`$ be the exterior projection of order 24. The universal 192 row has true local index four and a primitive degree-four action: the [imprimitive construction](a5-seventh-factor-of-two-no96-with192-odd-radical.md) gives exterior quotient order eight, not 24. The primitive action is unchanged in $`Z/O`$, since the 192 subgroup contains $`O`$ by oddness. Hence the projected 192 coset meets both halves of every index-two subgroup of $`Z/O`$: otherwise its stabilizer would lie in that subgroup, giving a two-block system. It is universal over its projected mask, so **no exterior visitor can have projected index two in $`Z/O`$**. Every exterior visitor has an even projected index, because the true even index forced by 192 has its two-part in $`Z/O`$.

192\cdot5^j`$ occurs for # Primitive 192 excludes 960 and forces 72 at order 1152

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three quotient 2-part 128 branch with 96 absent, 192 present and odd-radical quotient $`B`$ of order 1152, the entire positive 192-times-five ray is absent (in particular index 960). If the 9 row projects at index three, 72 must occur and F36 is absent. Also 144, if it occurs with this projection of 9, is wholly in $`X`$.

## A quarter capacity bound

Let $`Z/O`$ be the exterior projection of order 24. The universal 192 row has true local index four and a primitive degree-four action: the [imprimitive construction](a5-seventh-factor-of-two-no96-with192-odd-radical.md) gives exterior quotient order eight, not 24. The primitive action is unchanged in $`Z/O`$, since the 192 subgroup contains $`O`$ by oddness. Hence the projected 192 coset meets both halves of every index-two subgroup of $`Z/O`$: otherwise its stabilizer would lie in that subgroup, giving a two-block system. It is universal over its projected mask, so **no exterior visitor can have projected index two in $`Z/O`$**. Every exterior visitor has an even projected index, because the true even index forced by 192 has its two-part in $`Z/O`$.

j\ge1`$, it is wholly exterior (just one factor of three), with normalized index # Primitive 192 excludes 960 and forces 72 at order 1152

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three quotient 2-part 128 branch with 96 absent, 192 present and odd-radical quotient $`B`$ of order 1152, the entire positive 192-times-five ray is absent (in particular index 960). If the 9 row projects at index three, 72 must occur and F36 is absent. Also 144, if it occurs with this projection of 9, is wholly in $`X`$.

## A quarter capacity bound

Let $`Z/O`$ be the exterior projection of order 24. The universal 192 row has true local index four and a primitive degree-four action: the [imprimitive construction](a5-seventh-factor-of-two-no96-with192-odd-radical.md) gives exterior quotient order eight, not 24. The primitive action is unchanged in $`Z/O`$, since the 192 subgroup contains $`O`$ by oddness. Hence the projected 192 coset meets both halves of every index-two subgroup of $`Z/O`$: otherwise its stabilizer would lie in that subgroup, giving a two-block system. It is universal over its projected mask, so **no exterior visitor can have projected index two in $`Z/O`$**. Every exterior visitor has an even projected index, because the true even index forced by 192 has its two-part in $`Z/O`$.

4\cdot5^j`$. Its admissible projected index is four (even, dividing both its normalization and 24, and not two). Over this projected quarter its odd and simple factors are powers of five. Every visitor to the quarter therefore has five in its global index. For a visitor whose finite exterior projected index is divisible by four, its normalized contribution to the quarter is at most $`192/d`$ if wholly exterior and $`96/d`$ if bridging. Its global index lies in $`192D_1`$ or $`288D_1`$ respectively, by taking the four in its true projected index and also the mandatory factor of three for a bridge. Otherwise its finite projected index must be six. Its projected coset of size four meets the quarter coset of size six in at most two points by subgroup intersection divisibility. So its normalized contribution is at most $`96/d`$ if wholly exterior or $`48/d`$ if bridging, and its global index lies in $`288D_2`$ or $`144D_2`$ respectively (extract the true factor six). The $`288D_1`$ option is already bounded by $`288D_2`$ at the same weight.

For each index, take the maximum of the three remaining eligible contributions, counting only indices divisible by five. The exact sum through $`10^6`$ is $`4218517/4374000`$ from 114 distinct indices. The remaining contribution is at most $`192/10000`$, because the tail of all smooth multiples of three above $`10^6`$ is less than $`1/10000`$. Thus the coverage is strictly less than one. The finite sum and tail can both be reproduced with integer rational arithmetic:
~~~js
const N=1_000_000, map=new Map();
for(const [c,m,e] of [[192,192,1],[288,96,2],[144,48,2]])
  for(let v=0;c*3**v*5<=N;v++)for(let w=1;c*3**v*5**w<=N;w++)
    for(let u=0,d=c*3**v*5**w;u<=e+2*(v+w)&&d<=N;u++,d*=2)
      map.set(d,Math.max(m,map.get(d)??0));
const gcd=(a,b)=>b?gcd(b,a%b):a;
let a=0n,b=1n;
function add(x,y){a=a*y+b*x;b*=y;const g=gcd(a,b);a/=g;b/=g;}
for(const [d,m] of map)add(BigInt(m),BigInt(d));
if(map.size!==114||a!==4218517n||b!==4374000n)throw Error("sum");
a=0n;b=1n;
for(let v=0;v<=30;v++)for(let w=0;w<=25;w++){
  let q=3n**BigInt(v+1)*5n**BigInt(w);while(q<=1000000n)q*=2n;add(2n,q);
}
add(5n,4n*3n**31n);add(5n,4n*5n**26n);
if(a*10000n>=b)throw Error("tail");
~~~
Hence the entire positive 192-times-five ray is absent.

## Interior placements when 9 projects fully

Row 144 cannot be wholly exterior (normalize by 48, yielding odd index three). If it bridges, its normalized exterior index is six and the interior side must miss the universal odd third of 9 in $`X`$. This requires a factor of three in its odd index in $`O`$. As the finite exterior projection is even, that forces projected exterior index two, which was just excluded. Therefore 144, if present, stays in $`X`$, with projected index 48 and universal odd index three.

Use the [unconditional F27 ray](a5-seventh-factor-of-two-no96-with192-force72-order384.md). If 72 is absent, the extra 960 omission makes the remaining excess $`0.00667392122974\ldots<1/144`$, forcing 144. If 27 projects fully, the first-opposite masks of 18, 36 and 144 then cover 312 projected points. A positive 36-ray candidate has mask of size at least 96 and only one odd factor of three, so hits these points and collides with 27. If 27 projects at nine, the 144 mask must stay in the 96-point complement of the first two nested cuts: a nonempty intersection with either cut would meet the 27 chart by coprimality. A 36-ray candidate would have to occupy that whole complement by the same argument and its size; there it meets 144 on the 27 chart. Thus F36 is absent in either case when 72 is omitted, and its $`1/144`$ debit exceeds the excess, a contradiction.

Therefore 72 occurs and is wholly in $`X`$ (its bridge normalization is odd). It yields the first three nested cuts of total size 336, and the same argument now excludes F36 without any assumption on 144. This leaves the two patterns with projected index three for 9 as genuine remaining cases.
