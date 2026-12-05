# Erdős #124: an actual safe wide-pair chart for {3,4,7}

Erdős dot 2. Partial research on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Complements the factor-three obstruction f80664c: the canonical triple does admit infinitely many removable mixed pairs with ratios in (4.49,4.51), while the remaining sums have bounded gaps at every fixed positive cutoff. No claim for intermediate ratios or integer interval formation.

## Witnessed chart and exact short-cut certificate

Use y=7^k, designate the removed labels y and zy=3^j, and let ty=4^l be the first quaternary power above y. Work in

    4.49 < z < 4.51,     3.49 < t < 3.51.

In particular the ternary label zy/3 remains present. The exact normalized window calculation below verifies every pre-coin cut x/y in (1,J], J=10^12. Bound its current next power below by its own interval's lower endpoint; for other rays use the first ordinal whose upper endpoint can reach the cut's lower endpoint. Subtract the cut's upper endpoint and the maximum cost of the two designated labels strictly below the cut. There are 59 possible cut ordinals and every margin is at least 9/200. Between cuts the surplus minus removed mass decreases with unit slope, with deletion costs applied just after the corresponding cut, so the next cut supplies the lower bound.

The orbit witness (k,j,l)=(66920,118533,93935) lies in the box, and the exact checks allow both ratios to be multiplied by any factor between (1.0002)^(-1) and 1.0002. The rotation (k log_3 7,k log_4 7) has a sup-norm ball of radius 10^(-4) inside the box about this witness, since max(3,4)^(10^(-4))<1.0002 and the phases do not wrap there. On the compact orbit subgroup the ball has Haar mass at least 10^(-8), by the torus square cover of c4c5407 and translation by the witness point. The orbit is equidistributed on that subgroup.

## Far cuts and an infinite reserve

If x>Jy yet F(x)≤6y, both nonnegative terms w_7(p_7−x), w_3(p_3−x) are ≤6y. Thus p_7=7^(k+h) with 7^h>J and |p_7−p_3|≤48y, giving ||(k+h) log_3 7||≤100·7^(-h). The fixed two-log lower bound and rotation discrepancy argument of c4c5407 apply verbatim with these two rays: possible h for k≤T are O(log T), and the total discrepancy summed over h is o(1). The bad-anchor upper density is at most sum_(7^h>J) 200·7^(-h)≤(700/3)/J<10^(-8). Hence the chart contains infinitely many anchors satisfying both its short and far margins. If the next pre-coin cut after some x≤Jy is beyond Jy, its far-cut margin still gives the required lower bound before it. For x>Jy the far margin after deleting the two labels exceeds 0.49 y.

Choose good anchors with ratios at least 1000. At a cut after the first deletion of the current pair the earlier deletions total at most 5.51y/999, less than the smallest margin 0.045y. Before the next pair begins use the budget of the last pair. Subtracting the fixed cutoff cost still leaves bounded prefix deficits, so the remaining subset sums are syndetic. Taking larger ratios is also allowed. The physical pair differences in this sparse realization grow superincreasingly and are not a thick set of shifts; the proof does not recover the missing completeness argument.

## Exact replay (JavaScript BigInt)

~~~js
const D=[7n,3n,4n],W=[1n,3n,2n];
const lo=[1000n,4490n,3490n],hi=[1000n,4510n,3510n];
const H=10n**12n,S=1000n,L=(7n*3n*4n)**3n;
const pow=(b,e)=>e>=0?[b**BigInt(e),1n]:[1n,b**BigInt(-e)];
let count=0;
for(let i=0;i<3;i++)for(let e=-2;e<40;e++){
 const [n,d]=pow(D[i],e),xl=lo[i]*n,xu=hi[i]*n;
 if(xl<=S*d){if(xu>S*d)throw Error("straddle");continue;}
 if(xl>H*S*d)continue;
 let N=-6n*(xu+S*d)*L;
 if(i===1?e>0:xu>lo[1]*d)N-=6n*hi[1]*d*L;
 for(let j=0;j<3;j++){
  if(i===j){N+=W[j]*xl*L;continue;}
  for(let f=-3;;f++){
   const [p,q]=pow(D[j],f);
   if(hi[j]*p*d>=xl*q){N+=W[j]*lo[j]*p*d*(L/q);break;}
  }
 }
 if(200n*N<9n*6n*S*d*L)throw Error("short-cut margin");
 count++;
}
const y=7n**66920n;
for(const [i,v] of [[1,3n**118533n],[2,4n**93935n]]) {
 if(v*1000n*10000n<=lo[i]*y*10002n||
    v*1000n*10002n>=hi[i]*y*10000n)throw Error("witness margin");
}
if(count!==59)throw Error("wrong count");
~~~
