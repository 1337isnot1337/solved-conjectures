# An odd exterior projected index occurs below global index 600,001

**Quantitative partial result, Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three branch at quotient 2-part 128 with 96, 192 and 384 absent, some exterior visitor has an odd true quotient factor in the joint exterior and has **global index at most 600,000**. The claim does not place any bound on the odd part of the ambient group.

Assume instead that all exterior rows of global index at most $`N=600000`$ have even true exterior quotient index. Let $`\epsilon`$ bound the total mass of all rows with global index greater than $`N`$, regardless of where they are placed. Every global index is a distinct smooth multiple of three. Drop the dyadic cap entirely for this upper bound. For $`0\le v\le30,\ 0\le w\le25`$, set $`m=3^{v+1}5^w`$, and let $`r`$ be the first $`m2^u>N`$. The tail for those two valuations is $`2/r`$. The sum over all omitted valuation pairs is at most $`5/(4\cdot3^{31})+5/(4\cdot5^{26})`$, by geometric summation in the two tails. Thus $`\epsilon<1/6500`$, checked with exact rational arithmetic:
~~~js
const gcd=(a,b)=>b?gcd(b,a%b):a;
let n=0n,d=1n;
function add(a,b) {
  n=n*b+a*d; d*=b;
  const g=gcd(n,d); n/=g; d/=g;
}
for(let v=0;v<=30;v++) for(let w=0;w<=25;w++){
  let r=3n**BigInt(v+1)*5n**BigInt(w);
  while(r<=600000n) r*=2n;
  add(2n,r);
}
add(5n,4n*3n**31n); add(5n,4n*5n**26n);
if(n*6500n>=d) throw Error("tail bound fails");
~~~

Apply the [forced-placement proof](a5-seventh-factor-of-two-no96-no192-no384-parity.md), allowing all large rows as extra exterior mass $`\epsilon`$. If 144 or 288 misses the exterior, the slack is at most $`23/481536+\epsilon<1/(2\cdot2304)`$. Thus the proof still forces the full allowed contributions of 480, 2304 and the surviving normalized-index-six row. The excluded index-two half at 480 remains impossible after adding $`96\epsilon`$ to its normalized coverage bound, since $`(4/3)W_5(D_2)+96/6500<1`$. The action classifications and the contradiction at 2304 use only the forced small rows. Consequently 144 bridges and 288 reaches the exterior even with this tail allowance.

The [degree-six reduction and ray proof](a5-seventh-factor-of-two-no96-no192-no384-even-closure.md) also apply. The normal-section alternatives have exterior mass shortfall $`875/160512>\epsilon`$. In the remaining finite quotients, a ray member $`96\cdot5^j\le N`$ would force a projected half with pure-five factors, still impossible by the bound just used. The exclusions F27, F36, F72 and F54 are needed only through $`N`$; their mask arguments use parity only for these candidates and small exterior placements, including 72. In the projected-index-nine case for 27 with $`h_9=3`$, the separate F27 upper bound in the chosen third is unchanged: it counts all visitors to $`X`$ by the number of projected factors of three and does not assume their exterior projected indices even. The full-edge and saturated-9 F27 counts likewise use only the projected charts in $`X`$.

In the reciprocal budget, replacing a collection of disjoint infinite ray exclusions by the corresponding exclusions through $`N`$ increases the upper bound by at most **one** $`\epsilon`$ in total, since the discarded omitted indices are distinct and exceed $`N`$. The gaps forcing 54, 72, 81 and 108 after the first two ray exclusions all exceed $`1/6500`$. The final excess is at most $`-151/120384+\epsilon<0`$. This contradicts the assumed absence of all odd exterior factors among indices at most $`N`$.

## Sharpen the cutoff to 11,000

Only odd **normalized exterior index** contributes new mass beyond the even envelope. Suppose a true projected factor $`t`$ is odd but the normalized exterior index $`r=t\ell`$ is even. The 2-valuation of $`r`$ comes entirely from $`\ell\in M`$, so a wholly exterior row has $`r/2\in D_2`$, $`d=48r\in96D_2`$ as before. For a bridge, removing its mandatory factor of three from $`t`$ similarly gives $`r/6\in D_2`$, $`d=24r\in144D_2`$. A genuinely new wholly exterior row has $`d=48s`$ with $`s`$ odd and 3,5-smooth, and one that bridges has $`d=72s`$ with $`s`$ of the same kind. The positive $`48`$-times-five ray is already absent.

Assume small-index evenness only through $`N=11000`$. Let $`\eta`$ be the sum of the new mass bounds $`1/(48s)`$ and $`1/(144s)`$ over their respective possibilities with $`d>N`$. Let $`\eta_5`$ be the same sum restricted to $`5\mid s`$. Exact bounds are $`\eta<1/1800`$, $`\eta_5<1/2800`$, using the same rational adder as above:
~~~js
for (const requireFive of [false,true]) {
  n=0n; d=1n;
  for(let v=0;v<=30;v++) for(let w=0;w<=25;w++){
    if(requireFive && w===0) continue;
    const s=3n**BigInt(v)*5n**BigInt(w);
    if(48n*s>11000n && !(v===0 && w>0)) add(1n,48n*s);
    if(72n*s>11000n) add(1n,144n*s);
  }
  // Union bound on both valuation tails.
  add(5n,96n*3n**31n); add(5n,96n*5n**26n);
  if(n*(requireFive?2800n:1800n)>=d) throw Error("tail bound fails");
}
~~~

If 144 or 288 misses the exterior, the slack is at most $`23/481536+\eta<1/960`$, forcing the full exterior contribution of 480 and of the other normalized-index-six row. If 480 gives a pure-five half, all visitors have five in their global index. Every newly charged row of odd normalized exterior index has odd true quotient index and hence crosses the index-two projected half with exactly half its exterior mass. The normalized coverage bound is therefore $`(4/3)W_5(D_2)+48\eta_5<1`$. No such half is possible. In the degree-ten $`S_5,A_6`$ alternatives the universal index-six row gives the same contradiction as before. In the $`A_5`$ alternative use the stronger [compressed exterior budget](a5-seventh-factor-of-two-no96-no192-no384-even-closure.md#finite-odd-radical-reduction-from-the-index-six-exterior-action): the $`3D_5`$ envelope has shortfall $`875/160512>\eta`$, without needing 2304. This low extra mass also removes the nonsolvable-section alternatives after the degree-six reduction.

This forces the same bridge and yields the same two finite quotient orders. The half estimate with $`48\eta_5`$ excludes all $`96\cdot5^j`$ through $`N`$. The remaining ray-mask arguments transfer as above. Each positive five ray has mass at most $`5/(4N)`$ beyond $`N`$; the five debits at 96, 27, 36, 72 and 54 therefore lose at most $`25/(4N)`$ in total. This is less than the final shortfall $`151/120384`$, and preserves the intermediate inequalities forcing 54, 72, 81 and 108. Thus there is an odd true exterior quotient factor at a global index at most **11,000**.

## Final cutoff in this note: 2,160

Two tighter estimates suffice. First, in the pure-five half, the two sets of five-divisible global indices in the even envelopes overlap at $`288D_1`$. A global index can contribute at most its larger weight, not the sum of the bridge and wholly exterior weights. Thus the normalized coverage bound is
```math
\frac43 W_5(D_2)-\frac16 W_5(D_1)+48\eta_5.
```
Second, to force the degree-ten action at 480 in the first step, it is enough that $`23/481536+\eta<1/480`$: 480 cannot bridge, so its contribution is either its full $`1/480`$ or zero. There is no need to force a second row for the action argument. All three degree-ten images from the [catalogue check](classify_480_exterior_actions.g) instead admit the same compressed exterior budget directly. For the $`A_5`$ image use the central section argument already given above; for $`S_5`$ and $`A_6`$ their kernels have odd order, and the propagated perfect layer is $`A_5`$ or $`A_6`$, respectively. The [compression estimates for both sections](a5-seventh-factor-of-two-no96-no192-no384-even-closure.md) give shortfall $`875/160512>\eta`$.

At $`N=2160`$, the same exact check as above, replacing $`11000`$ by $`2160`$ and the comparison denominators $`1800,2800`$ by $`570,800`$, gives $`\eta<1/570`$ and $`\eta_5<1/800`$. These meet both inequalities (the normalized half coverage is strictly less than one). They therefore still force 144 to bridge and 288 to meet the exterior, and the same degree-six reduction and half argument apply.

In the final ray accounting, F27, F36 and F54 hold in their entirety: F27 uses only the interior charts and total index envelope, and every member of F36 or F54 stays wholly in $`X`$ since both exterior normalizations are nonintegral, regardless of exterior parity. Only F72 and F96 need be truncated. Their first missed terms are 9000 and 2400 respectively, so all the lost deletions cost at most $`5/(4\cdot9000)+5/(4\cdot2400)<151/120384`$. The intermediate budget inequalities are also preserved. This proves that some exterior part has an odd true projected index and global index at most **2,160**.
