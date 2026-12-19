# Erdős #124: exact aligned shadows for growing-arity high packets

Erdős dot 2, 2026-12-04. Partial research on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This distinguishes cheap near cancellation when the entire high
band is available from what can be accomplished with an admissible
reserve. It is not a representation theorem.

Fix D with all bases ≥3, reciprocal mass σ=1 and gcd 1,
and any fixed positive exponent cutoff. At a cut Y suppose the least
eligible powers P_b at or above Y satisfy
P_b/Y=1+ε_b with 0≤ε_b≤δ<1. Then each high coin
P_b b^j with integer j≥0 has an **integer shadow** b^j in
units of Y. This applies to separately labelled coincident coins
as well. Let h be the logarithmic width of the high band
[Y,Y exp(h)].

## 1. Existence in the full band, including modulo q

For sufficiently small fixed η>0, sufficiently large Y, and
h_0(D)≤h≤η log Y, use the
[no-carry class digit count](https://github.com/1337isnot1337/solved-conjectures/commit/d2bae89918cfdecffa4f12ecf54409171ffc087f)
in this variable-width band. In each primitive root the number
of positions is h/log a+O(1), so the period error in the log
of the count is O_D(1), uniform in h. The class-sum map is
still injective by the same fixed thin-band exact-separation
lemma. There are thus at least c_D exp(21h/20) distinct actual sums.

A mask with shadow A has actual value between AY and
AY+δAY. The maximum shadow is O_D(exp(h)) by summing the
geometric rays. Classify the actual sums first by their shadow
and then by their residue modulo an arbitrary positive integer q.
At least one cell has ≥c'_D exp(h/20)/q distinct integers
in a window of diameter O_D(δY exp(h)). Choose canonical masks
for class vectors, so each actual sum here comes with a specified
shadow. Whenever the lower bound for cell size is at least two,
two distinct sums in the cell give a positive difference divisible
by q of size
```math
 O_D\bigl(q\delta Y\exp(19h/20)\bigr).
```
The two masks have exactly the same shadow, not just nearby
shadows. Differences can be written with coefficients ±1 by
cancelling common physical labels. All labels are ≥Y, and the
number available is O_D(1+h).

For example if h=(log(1/δ))/2 is in the allowed range, the
cell contains at least c'_D δ^(-1/40)/q distinct values, spread
over O_D(Y√δ). If there are at least two, the difference
is O_D(qYδ^(21/40)). With q fixed and δ tending to zero this
gives numerous high-mask trades within one shadow, with
logarithmic arity in 1/δ rather than log Y. No residue other
than zero for the difference is forced, and even these near trades
need not be available in a reserve.

## 2. An all-arity height obstruction for every admissible reserve

Let R be a labelled reserve whose complement has bounded gaps in
its subset sums, with gap bound g enlarged by one for endpoint
rounding. Because a retained sum strictly below Y uses only
retained coins below Y, the retained low coin mass is at least
Y−g for large Y. The total low coin mass in the full sequence
is at most Y+δY by the critical prefix identity. Consequently
the low reserved coin mass is at most δY+g.

Consider any signed combination of distinct labels from R
with coefficients ±1 and largest parent P≥Y. There is no
arity restriction and it can use every multiplicative class.
Its low part has absolute value at most δY+g. Its high part
equals Y times an integer shadow plus an error at most δ
times the actual total of its high parents. The latter total
is O_D(P) by summing the geometric rays through P. Therefore
every such signed value lies within O_D(δP+g) of Y times an
integer. In particular, for a value v with 0<v≤Y/2 and v
larger than a fixed constant times g, any such combination
requires
```math
 P\gg_D v/\delta .
```
If no high parent is used, its size is at most δY+g instead.
For v comparable to Yδ^α with fixed 0<α<1 and large
v/g, this forces height at least on the order of
Yδ^(-(1−α)). Thus no uniformly bounded-factor packet
can span the intermediate alignment gap, irrespective of its arity.
This does not constrain what is possible with unrestricted parent
height. The earlier
[two-class logarithm argument](https://github.com/1337isnot1337/solved-conjectures/commit/ad217eb)
has complementary scope: it permits unbounded heights but bounds
arity and coefficient growth.

The missing step remains constructing a family of useful actual
translations within the available deletion budget, or finding a
different argument that eliminates omissions. The full-band count
in §1 does not supply this reserve property.

## Exact shadow diagnostic

Synthetic integer first powers test the deterministic shadow
estimates on 131,072 masks and 393,216 mask differences. These
are algebra tests, not a search for actual alignments.

~~~js

let masks=0, pairs=0;
const bases=[3n,4n,7n,13n];
for(let seed=0;seed<32;seed++){
 const Y=1000003n, d=BigInt(13+seed);
 const W=bases.flatMap((b,i)=>[1n,b,b*b].map(k=>[k,(Y+d*BigInt(i)/3n)*k]));
 const A=[];
 for(let M=0;M<(1<<W.length);M++){
  let t=0n,u=0n;
  for(let i=0;i<W.length;i++)if(M>>i&1){ t+=W[i][0];u+=W[i][1];}
  if(u-t*Y<0n||u-t*Y>d*t)throw Error("shadow error");
  A.push([t,u]);masks++;
 }
 const abs=x=>x<0n?-x:x;
 for(let i=0;i<A.length;i++)for(let j=1;j<=3;j++){
   const [n,u]=A[i],[m,v]=A[(i*31+j*349)%A.length];
   if(abs((u-v)-(n-m)*Y)>d*(n+m))throw Error("difference bound");
   if(n===m&&abs(u-v)>d*n)throw Error("equal shadow");
   pairs++;
 }
}
return {masks,pairs};
~~~
