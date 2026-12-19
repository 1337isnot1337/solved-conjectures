# Erdős #124: strict-mass power-law omissions and the exceptional aligned cuts

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

For $1<\sigma<2$, base set $`D\subseteq\{3,4,\ldots\}`$ of gcd
one, and any fixed positive cutoff, **if omissions are infinite
then they obey the power-law count and separated cluster
conclusions** of the prior tree, provided any of the following
holds:

* $\sigma-1\ge (10^{40}-1)^{-1}$;
* $D$ contains either $(3,4)$ or $(3,10)$;
* there is no aligned integer cut $n>10^{40}$ with $S_0(n)=n$.

Here $S_0(n)$ is the mass of the labelled powers of exponent
at least zero that are strictly below $n$. The first two
conditions each imply the third. This does not contradict
the existing uniform density-one theorem: a power-sized
omission set can still have density zero. No cofinite result
is claimed, nor a bound for the uncovered cases.

## 1. Strict alignment reduces to a finite exceptional-cut test

The exact aligned surplus is
$F_0(n)=S_0(n)+\sigma-n$. Since $S_0(n)\ge\sigma(n-1)>n-1$,
it is always at least $\sigma$. Unless $S_0(n)=n$, the
surplus is at least $1+\sigma>2$. If $S_0(n)=n$, then
```math
 0\le\sum_b\frac{p_b(n)-n}{b-1}
     =1-(\sigma-1)(n-1)<1.
```
Thus $(\sigma-1)(n-1)\le1$, and the next powers are even
closer to $n$ than in the critical low-cut census. In
particular its uniform [sparse pair exclusion](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae)
for $10^6\le n\le10^{40}$ applies, because the mass
there was only bounded below by one. The upper bound
$n\le1+1/(\sigma-1)$ proves the first bullet. For the
second bullet, the global pair checks in the same census
apply to the stricter offset bounds and exclude a large
cut (the $(3,4)$ intervals end at 3 and $(3,10)$ at 9).

For $n\le10^6$ the first replay is the mass sieve with
budget one: at most $m$ large bases, where
$m(m+1)\le2(n+m-1)$. At each surviving cut enumerate the
small bases $b\le n$ (each satisfying the individual
offset test; the code uses a harmless budget-two
superset at this second step). The number of bases above
$n$ must be exactly $n-S_{0,\rm small}(n)$, since each
contributes its exponent-zero label and no other.
For fixed cardinality their reciprocal mass is at most
that of the smallest possible consecutive bases above
$n$. Only two small parts survive: $`\{3\}`$ at $n=3$
with two extras, and $`\{3,9\}`$ at $n=9$ with four.
The strict-mass two-extra possibilities at 3 are
$`\{4,5\}`$ and $`\{4,6\}`$ by sorting. The four-extra
possibilities at 9 are $`\{10,11,12,13\}`$ and
$`\{10,11,12,14\}`$, obtained by exact strict
Egyptian-fraction enumeration of a reciprocal total
above $3/8$. The recursion bounds its next denominator
$d$ by $dR<j$ where $R$ is the positive remaining
threshold and $j$ the number of slots; no branch reaches
a nonpositive threshold before its final slot (three
extras could contribute at most $1/9+1/10+1/11<3/8$).
All four families contain one of the globally certified
pairs, so this classifies *all* their small cuts without
an extrapolation past the cutoff.

## 2. Ordinary aligned charts in strict mass

If there is no aligned cut $S_0(n)=n$, take a small
generic attainable displacement near alignment. With
three or more classes choose three distinct class labels
near the bottom $y$; the least can be one of the chosen
labels. The prefix weight is now $S=(\sigma+O(\varepsilon))y-C_s$,
so there is a margin of order $y$ between the chosen
coins and $S$, and $S<2y$. Use the
[double-covered interval](https://github.com/1337isnot1337/solved-conjectures/commit/0aec680)
with least reserved label $u=y$, and the fixed tail cost
eventually negligible. The necessary surplus threshold
is $2y+2m+C_s$ for some small fixed fractional margin $m/y$.
Cuts up to the last reserved label have deficit at most the cut
value, less than the cover length. From that label until the
end of the cluster, the three chosen rays have already passed
their initial coins; each contributes at least $`1-O_D(\\varepsilon)`$
to the normalized nonnegative offset sum, so the surplus still
exceeds the threshold. After the initial cluster, on a fixed normalized horizon
the aligned bound $F_0(n)\ge1+\sigma$ persists with
strict room (the comparison also holds at noninteger
aligned cuts by rounding up). Beyond a sufficiently large
fixed horizon, $F(x)\ge(\sigma-1)x$ gives the needed
surplus without any far rejection. Thus the compact
phase chart recurs with positive lower density.

For exactly two classes some class has at least two base
labels: with only two bases $\ge3$, mass is less than
one. Put the duplicate class below the other one in a
near-aligned chart (use multiples of the primitive log
periods as in the [two-class proof](https://github.com/1337isnot1337/solved-conjectures/commit/5b52b2c)).
Withhold two labels of that lower value and one of the
upper, and use the nested optional counts. Its threshold is
$2v+2m+C_s$, still satisfied by the same strict margin.
All primitive classes have reciprocal mass below one
since 2 itself is excluded, by the geometric bound in
that proof, so first-split noncancellation is unchanged.
The complementary band construction thus feeds the
[Subspace Theorem collision](https://github.com/1337isnot1337/solved-conjectures/commit/6ba53f6)
and [near-collision](https://github.com/1337isnot1337/solved-conjectures/commit/b39aea7)
bounds.

## 3. Witnessed nonaligned charts for the four exceptions

The last replay gives integer exponent vectors witnessing
boxes with independent relative multiplier intervals
$[0.999,1.001]$ around each normalized power; the 3 and 9
coordinates, when present, stay exactly 1 in the anchor
orbit (take the progression of even anchor exponents in
the latter case). The fixed 3-power is the least label
$u=y$, and the script designates two other reserved
labels $v,w$ in distinct classes, with $u<v<w$.
For an orbit point in the box take $m=y/200$ and
assume $C_s\le y/200$. Endpoint inequalities guarantee
$P=S-2m\ge v$, $w\le v+P$, and $S<2y$ for these margins.
The interval from the lower-pair cover has length
$G=P+w+v-u>w$, so all cuts at or below $w$ are safe.
At each larger coin cut up to $600y$, an exact rational
interval certificate gives $F(x)>2.1y$ throughout the
box. Beyond that the strict mass bound suffices. This
surplus exceeds $2y+2m+C_s$. Each box contains a point
of the actual restricted orbit, hence a relative open
ball with positive recurrence density. There is no
assumption that all its ambient phase coordinates are
independent. Distinct-class first splits and the same
tree therefore apply to these four families as well.

## Exact replays

Run blocks in function bodies. The mass sieve and count
search use 43 subset nodes after screening. The second
block enumerates the two four-extra completions. The last
block establishes the 57 local rational cut bounds across
the four boxes; it does not perform a fixed-cutoff
representation search.

~~~js

const MAX=1000000,S=1000000000;
const diff=new Float64Array(MAX+2);
for(let b=3;b<=MAX;b++){
 const up=Math.floor((S+b-2)/(b-1));
 for(let p=b;p<=3*MAX;p*=b){
  const lo=Math.max(b,p-(b-1)), hi=Math.min(p,MAX);
  if(lo<=hi){diff[lo]+=up;diff[hi+1]-=up;}
 }
}
let mass=0,cuts=[];
for(let n=2;n<=MAX;n++){
 mass+=diff[n];
 let m=Math.floor((1+Math.sqrt(8*n-7))/2);
 while(m*(m+1)>2*(n+m-1))m--;
 while((m+1)*(m+2)<=2*(n+m))m++;
 if(mass+m*Math.floor((S+n-1)/n)>=S)cuts.push(n);
}

const gcd=(a,b)=>b?gcd(b,a%b):a;
const norm=(a,b)=>{let g=gcd(a<0n?-a:a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>norm(a*d+b*c,b*d);
const hits=[];let nodes=0;
for(const n of cuts){
 let E=[];
 for(let b=3;b<=n;b++){
  let p=b,S=1;
  while(p<n){S+=p;p*=b;}
  if(p-n<=b-1&&S<=n)E.push([b,S]);
 }
 function ESearch(i,B,cap,M) {
  nodes++;
  if(cap<0)return;
  if(i===E.length){
   let bound=M;
   for(let j=0;j<cap;j++)bound=add(bound,[1n,BigInt(n+j)]);
   if(bound[0]>bound[1])hits.push({n,B,cap,max:bound.map(String)});
   return;
  }
  ESearch(i+1,B,cap,M);
  const [b,S]=E[i];ESearch(i+1,[...B,b],cap-S,add(M,[1n,BigInt(b-1)]));
 }
 ESearch(0,[],n,[0n,1n]);
}
return {hits,nodes};

~~~

~~~js
const gcd=(a,b)=>b?gcd(b,a%b):a;
const norm=(a,b)=>{const g=gcd(a<0n?-a:a,b);return [a/g,b/g];};
const sub=([a,b],[c,d])=>norm(a*d-c*b,b*d);
const hits=[];
function go(R,j,d,A){
 if(!j){if(R[0]<0n)hits.push(A);return;}
 if(R[0]<=0n)throw Error("unbounded tail");
 for(let a=d;a*R[0]<BigInt(j)*R[1];a++)
  go(sub(R,[1n,a]),j-1,a+1n,[...A,Number(a+1n)]);
}
go([3n,8n],4,9n,[]);
return hits;
~~~

~~~js

const rows=[
 [ [3,4,5], [1,1,1], 1,2],
 [ [3,4,6], [8,7,5], 2,1],
 [ [3,9,10,11,12,13], [6,3,3,3,3,3], 2,3],
 [ [3,9,10,11,12,14], [4,2,2,2,2,2], 2,3] ];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const stats=[];
for(const [D0,E,v,w] of rows){
 const D=D0.map(BigInt),y=3n**BigInt(E[0]),scale=1000n*y;
 const X=D.map((b,i)=>b**BigInt(E[i]));
 const L=X.map((x,i)=>x*(D[i]===3n||D[i]===9n?1000n:999n));
 const U=X.map((x,i)=>x*(D[i]===3n||D[i]===9n?1000n:1001n));
 const W0=D.reduce((a,b)=>a*(b-1n),1n), W=D.map(b=>W0/(b-1n)), den=W0*scale;
 const SL=L.reduce((s,a,i)=>s+a*W[i],0n),SU=U.reduce((s,a,i)=>s+a*W[i],0n);
 if(L.some(a=>a<scale)||U.some((a,i)=>a>=scale*D[i])||L[v]<=scale||U[v]>=L[w]||
    SL*100n<100n*W0*U[v]+2n*den||SU>=2n*den||
    (L[v]*W0+SL-U[w]*W0)*100n<2n*den)
  throw Error("bad chart"+D0);
 const mass=W.reduce((a,b)=>a+b,0n);
 if(10n*600n*(mass-W0)<=21n*W0)throw Error("far cut");
 let m=10n**100n, count=0;
 for(let i=0;i<D.length;i++)for(let p=1n;L[i]*p<=600n*scale;p*=D[i]){
  if((i===w&&p===1n)||U[i]*p<=L[w])continue;
  let F=-W0*U[i]*p;
  for(let j=0;j<D.length;j++){
   let q=1n;if(i===j)q=p;else while(U[j]*q<L[i]*p)q*=D[j];
   F+=W[j]*L[j]*q;
  }
  if(F*10n<=21n*den)throw Error("near cut");
  if(F<m)m=F;count++;
 }
 let g=gcd(m,den);stats.push([D0,count,String(m/g)+"/"+String(den/g)]);
}
return stats;
~~~
