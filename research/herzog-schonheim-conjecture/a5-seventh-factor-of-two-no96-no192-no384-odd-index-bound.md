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
