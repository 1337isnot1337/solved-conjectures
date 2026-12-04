# Erdős #124: uniform census of aligned cuts of surplus at most two

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

For *every* critical gcd-one family, the following table exhausts
all integer cuts $2\le n\le 10^{40}$ with aligned surplus $F_0(n)\le2$.
For each family appearing in the table, its list is also valid for
all $n>1$ (a separate two-base certification below). This does not
exclude unlisted families whose first small cut is beyond $10^{40}$.
It does not establish completeness.

| n | Surplus | Base sets |
|---|---|---|
| 2 | 2 | {3,4,7} |
| 3 | 1 | {3,4,7} |
| 3 | 2 | {3,5,7,13}; {3,5,6,21}; {3,4,8,43}; {3,4,9,25}; {3,4,10,19}; {3,4,11,16} |
| 4 | 2 | {4,5,6,7,21} |
| 9 | 2 | {3,9,10,11,16,19,25}; {3,9,10,11,13,19,41}; {3,9,10,11,13,16,73} |

Consequently the [unique-tight-cut binary-tree criterion](https://github.com/1337isnot1337/solved-conjectures/commit/0aec680)
applies to seven of these families (all those other than {3,4,7},
{3,4,8,43}, {3,4,9,25} and {3,4,11,16}). This is a lower bound on the count
*conditional on infinite omissions*, not a claim of completeness.
The three other surplus-two families have just three multiplicative
classes, so that criterion as stated does not apply.

## 1. Exhaustive sieve through one million

Use $p_b(n)$ for the next power and set $w_b=1/(b-1)$,
$c_b=(p_b(n)-n)w_b$. Criticality gives $\sum w_b=1$
and $F_0(n)=\sum c_b$, so a candidate base requires $c_b\le2$.
For $3\le b\le n$, generate the inclusive candidate intervals
$[\max(b,p-2(b-1)),p]$ over positive powers $p$ of $b$.
These intervals are disjoint for each base. The sum of *all*
candidate masses is an upper bound, rounded upward with scale
$10^9$. For $b>n$, the minimal cost of any $m$ such bases
is at least $m(m+1)/(2(n+m-1))$, using the consecutive smallest
offsets and monotonicity of $i/(n+i-1)$. The mass is at most $m/n$.
The sieve leaves 18 cuts.

At each surviving cut, split at $2n$. For $b\le 2n$, enumerate
all subsets of candidates with residual mass $R$ and budget $C$.
For any integer $1\le t\le n+1$, the remaining mass is at most
$C/t+\sum_{b\le2n}\max(0,w_b-c_b/t)$ over remaining candidates
because for $b>2n$ the offset exceeds $t$. This is exact
branch pruning, with the best $t$ chosen at the root.
Each tail base costs more than $1/2$, so there are at most
three of them. If their number is $j$, their total cost is
$j-(n-1)R$; enumerate all strictly increasing denominators
at least $2n$ whose reciprocal sum is $R$. For $j$ remaining
denominators, the first is at most $j/R$; the last must be exactly
$1/R$. The target surplus is integral at integer cuts. The code
checks gcd one before reporting. The 18 searches took 3,044
subset nodes and 181 Egyptian-fraction nodes.

## 2. Uniform sparse sieve through $10^{40}$

For $101<b\le n$, exponent 1 allows only $b=n$.
For any fixed exponent $e\ge2$, there is at most one such base:
for two $u<v$ their powers differ by at least
$v^2-(v-1)^2=2v-1$, exceeding $2(v-1)$.
Also $b^e\le3n$ and $b\ge102$. Thus the total mass of these
bases is at most $\log(3n)/(101\log102)$. The mass above $n$
is at most $(2\sqrt n+3)/n$ by the preceding calculation.
For $10^6\le n\le10^{40}$ the sum of these bounds is less
than $1/4$. A single multiplicative class without base 2
has mass at most $3/4$ by the geometric bound in
[8a12427](https://github.com/1337isnot1337/solved-conjectures/commit/8a12427).
Thus some independent pair of bases at most 101 is necessary.
The exact interval intersection check excludes all 4,831 pairs
in this range. No heuristic floating-point logarithm is used for
the pair check.

## 3. Global certification for the listed families

Each listed family contains one of $(3,4),(3,5),(4,5),(3,10)$.
Suppose $n>10^{40}$ and $a^i,b^j$ are their next powers at a
small cut. They are distinct and within 18 of each other.
Put $m=\max(i,j)$. The degree-one two-log
[Matveev theorem](https://doi.org/10.1070/IM2000v064n06ABEH000314)
in its explicit multiplicative form (e.g. Theorem 2.1
[here](https://pure.mpg.de/rest/items/item_3257551_3/component/file_3279391/content#page=2))
gives $|a^i/b^j-1|>\exp(-10^{10}(1+\log m))$
(choose $A_1=A_2=3$). On the other hand the ratio differs
from 1 by at most $18/n$; $m\le\log(n+18)$ as both bases
are at least 3. Hence $m-4<10^{10}(1+\log m)$, which
forces $m<10^{15}$ by monotonicity beyond that point.

Let $M=10^{15}$. The exact certificate below gives a reduced
$p/q$ with $2M\le q\le10^{18}$ and
$|\log a/\log b-p/q|<1/(2Mq)$. No fraction $j/i$ with
$i\le M$ equals $p/q$, so their separation is at least $1/(Mq)$.
It follows that $|\log a/\log b-j/i|>1/(2Mq)$,
whereas the close powers give at most $18/n$ (using $\log b>1$).
These contradict $n>10^{40}$. The code uses
$\log b=2\sum_{k\ge0} ((b-1)/(b+1))^{2k+1}/(2k+1)$;
integer floors of the first 512 terms and a geometric
remainder bound enclose the log. The Euclidean algorithm
produces reduced fractions; cross-products verify the
approximation directly on both endpoints.

## Replays

Run each block in a function body. The first block produces
the table, the second the empty sparse sieve, and the third
the four rational certificates (plus overlapping power intervals
as a redundant exact check). The fixed-scale integer sieve fits
below $2^{53}$: even $10^6$ simultaneously active bases rounded
by at most $5\cdot10^8$ would fit, and intermediate powers
are at most $3\cdot10^{12}$.

~~~js

const MAX=1000000,S=1000000000;
const diff=new Float64Array(MAX+2);
for(let b=3;b<=MAX;b++){
 const up=Math.floor((S+b-2)/(b-1));
 for(let p=b;p<=3*MAX;p*=b){
  const lo=Math.max(b,p-2*(b-1)), hi=Math.min(p,MAX);
  if(lo<=hi){diff[lo]+=up;diff[hi+1]-=up;}
 }
}
let mass=0,cuts=[];
for(let n=2;n<=MAX;n++){
 mass+=diff[n];
 let m=Math.floor((3+Math.sqrt(16*n-7))/2);
 while(m*(m+1)>4*(n+m-1))m--;
 while((m+1)*(m+2)<=4*(n+m))m++;
 if(mass+m*Math.floor((S+n-1)/n)>=S)cuts.push(n);
}

const gcd=(a,b)=>b?gcd(b,a%b):a;
const mk=(a,b)=>{let g=gcd(a<0n?-a:a,b);return [a/g,b/g]};
const sub=([a,b],[c,d])=>mk(a*d-c*b,b*d);
const add=(x,[a,b])=>sub(x,[-a,b]);
const pos=([a,b])=>a>0n?[a,b]:[0n,1n];
const hits=[];let nodes=0, egyptNodes=0;
for(const nc of cuts){
 const n=BigInt(nc), E=[];
 for(let b=3n;b<=2n*n;b++){
  let p=b;while(p<n)p*=b;
  if(p-n<=2n*(b-1n))E.push([b,p-n,b-1n]);
 }
 let min=[99n,1n],t0=1n;
 for(let t=1n;t<=n+1n;t++){
  let q=[2n,t];for(const [,d,w] of E)q=add(q,pos([t-d,t*w]));
  if(q[0]*min[1]<min[0]*q[1]){min=q;t0=t;}
 }
 const Fsum=[[0n,1n]];
 for(let i=E.length-1;i>=0;i--){const[,d,w]=E[i];Fsum.unshift(add(Fsum[0],pos([t0-d,t0*w])));}
 function emit(arr,F){if(arr.reduce(gcd)!==1n)return;hits.push([nc,Number(F),arr.map(String)]);}
 function egypt(R,j,d,A,F){
  egyptNodes++;
  if(R[0]<=0n)return;
  if(j===1){if(R[1]%R[0]===0n&&R[1]/R[0]>=d)emit([...A,R[1]/R[0]+1n],F);return}
  for(let a=d>R[1]/R[0]+1n?d:R[1]/R[0]+1n;a<=BigInt(j)*R[1]/R[0];a++)
   egypt(sub(R,[1n,a]),j-1,a+1n,[...A,a+1n],F);
 }
 function choose(i,R,C,A){
  nodes++;
  if(R[0]<0n||C[0]<0n||sub(add(Fsum[i],[C[0],C[1]*t0]),R)[0]<0n)return;
  if(!R[0]){
   if(C[0]%C[1]===0n)emit(A,2n-C[0]/C[1]);return;
  }
  if(i<E.length){
   choose(i+1,R,C,A);
   const [b,d,w]=E[i];choose(i+1,sub(R,[1n,w]),sub(C,[d,w]),[...A,b]);
   return;
  }
  let V=sub(C,[-(n-1n)*R[0],R[1]]);
  if(V[0]%V[1])return;
  for(let j=1n;j<=3n;j++)if(j<=V[0]/V[1]&&j*R[1]>=2n*n*R[0])
    egypt(R,Number(j),2n*n,A,2n-(V[0]/V[1]-j));
 }
 choose(0,[1n,1n],[2n,1n],[]);
}
return {hits,nodes,egyptNodes};

~~~

~~~js

const cap=10n**40n, floor=1000001n, B=101;
const P=[[],[],[]],vec=[[],[],[]];
for(let b=3;b<=B;b++){
 const s=2n*BigInt(b-1);P[b]=[];
 for(let x=BigInt(b);x<=cap+s;x*=BigInt(b))if(x>=floor)P[b].push([x-s,x]);
 let base=b,k=[];for(let p=2;p<=base;p++){let e=0;while(base%p===0){e++;base/=p}if(e)k.push([p,e]);}
 vec[b]=k;
}
function independent(a,b){const x=vec[a],y=vec[b];return x.length!==y.length||x.some(([p,e],i)=>p!==y[i][0]||e*y[0][1]!==x[0][1]*y[i][1]);}
let pairs=0, hits=[];
for(let a=3;a<=B;a++)for(let b=a+1;b<=B;b++)if(independent(a,b)){
 pairs++;let i=0,j=0;while(i<P[a].length&&j<P[b].length){
  const [l,r]=P[a][i],[L,R]=P[b][j];
  let lo=l>L?l:L,hi=r<R?r:R;if(lo<floor)lo=floor;if(hi>cap)hi=cap;
  if(lo<=hi)hits.push([a,b,String(lo),String(hi)]);
  if(r<R)i++;else j++;
 }
}
return {pairs,hits};

~~~

~~~js

const pairs=[[3n,4n],[3n,5n],[4n,5n],[3n,10n]], M=10n**15n, L=10n**65n, H=10n**40n;
const logs=new Map();
for(const b of [3n,4n,5n,10n]){
 const x=b-1n,y=b+1n, len=512n;let X=x,Y=y,lo=0n;
 for(let i=0n;i<len;i++){lo+=2n*L*X/((2n*i+1n)*Y);X*=x*x;Y*=y*y;}
 if(2n*L*X*y*y>=(2n*len+1n)*Y*(y*y-x*x))throw Error("log tail");
 logs.set(b,[lo,lo+len+1n]);
}
const cert=[];
for(const [a,b] of pairs) {
 const [al,au]=logs.get(a),[bl,bu]=logs.get(b);
 let i=al,j=bu,p0=0n,p1=1n,q0=1n,q1=0n;
 while(q1<2n*M){let k=i/j;[i,j]=[j,i%j];[p0,p1]=[p1,k*p1+p0];[q0,q1]=[q1,k*q1+q0];}
 const abs=x=>x<0n?-x:x;
 if(q1>10n**18n||2n*M*abs(p1*bu-q1*al)>=bu||2n*M*abs(p1*bl-q1*au)>=bl)throw Error("separation");
 let overlaps=[];
 for(let A=a;A<=H+18n;A*=a)for(let B=b;B<=H+18n;B*=b){
  const lo=(A-2n*(a-1n)>B-2n*(b-1n)?A-2n*(a-1n):B-2n*(b-1n));
  const hi=A<B?A:B;
  if(lo<=hi)overlaps.push([String(lo),String(hi)]);
  if(B>A+18n)break;
 }
 cert.push([String(a),String(b),String(q1),overlaps]);
}
return cert;
~~~
