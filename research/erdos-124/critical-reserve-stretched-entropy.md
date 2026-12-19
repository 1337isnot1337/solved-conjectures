# Erdős #124: finite-scale control of the critical reserve spectrum

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
Use any of the critical near-safe phase calendars of the
[exponential gap-tail checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/8e701442a430d8c472ba9ff8f00430adde65dd78).
That result held for fixed gap thresholds followed by a limit
in the length of the observed exponent interval. Here a separation
argument controls thresholds growing with the observation length.

## 1. Finite-horizon gap count

For each eligible base $d$, write $Z_d(N,J)$ for the number of
length-$`J`$ windows starting in $[1,N]$ with no conservatively
safe exponent. There exist constants $c,C,J_0>0$ with
```math
 Z_d(N,J)\le C\log(2N)(1+Ne^{-cJ})\qquad (J\ge J_0).
```
Also $Z_d(N,J)=0$ for $J>C\log(2N)$ after increasing $C$.

Indeed a wholly unsafe window forces indices $j$ within it and
$h\ge c_0J$ with $`\|m\alpha\|\le B d^{-h}`$, $m=j+h$,
for $`\alpha=\log d/\log b_*`$ and the fixed independent base
$`b_*`$ from the conservative test. This is the deep-return
argument of the gap-tail checkpoint, not an asymptotic assertion
about how often such windows occur. Matveev's bound
$`\|m\alpha\|\ge a(1+m)^{-A}`$ forces $h=O(\log(2+j))$.
Even when $J$ has no prior upper bound, $j\le N+J$ implies
$J\ll\log(2+N+J)$ and hence $J=O(\log(2N))$ for any witnessed
window. The witness index is therefore $m\le N+C\log(2N)$.

Any two distinct witnesses (even from different windows in this base)
satisfy $`\|(m-m')\alpha\|\le 2B\exp(-c_0 J\log d)`$.
The same lower bound applied to $|m-m'|$ puts them at least
$c_1\exp(c_2J)$ apart. There are at most $O(1+Ne^{-c_2J})$
possible witness indices in the indicated range. One witness
can serve at most $O(\log(2N))$ window starts because both
its offset $h$ and the window length $J$ are at most that size.
This proves the finite-horizon estimate on the actual orbit;
it needs no counting result for shrinking multidimensional boxes.

## 2. Finite-horizon gap mass in the greedy reserve

Use the greedy cycle through eligible bases with fixed
multiplicative spacing as before. Fix one selected base $d$
and write its chosen exponent indices as $j_1<j_2<\cdots$.
Then
```math
 \sum_{i:\,j_{i+1}\le N,\ j_{i+1}-j_i>L}(j_{i+1}-j_i)
 \ \ll_D\ \log(2N)(1+N e^{-c_D L})
 \qquad(L\ge L_0).
```
For the union of reserved coins, use logarithmic time. In each
gap above the previous coin's log value plus the fixed spacing
buffer and below the next selected coin's log value, no
conservatively safe index of the requested base occurs.
If the gap exceeds a fixed large multiple of $J$, at least half
of it comprises times at which the next $J$ exponent indices
in that requested base are wholly unsafe. Charge these disjoint
time intervals to the counted windows; each start accounts
for a log-time interval of length at most $\max_b\log b$.
For all reserved coins up to $d^N$, exponent indices of starts
are at most $O_D(N)$. The preceding finite bound therefore
controls total union gap length above a fixed multiple of $J$.
A single-base gap contains at most $|D|$ consecutive union gaps;
one exceeding $L\log d$ contains a union gap of at least
$L\log d/|D|$, and is at most $|D|$ times the sum of such large
constituent gaps. This gives the formula with changed constants.
Each individual exponent gap is still $O_D(\log(2N))$ up to $N$.

## 3. Stretched-exponential Fourier level sets

Define $P_N(\theta)=\prod_{j_i\le N}|\cos(\pi d^{j_i}\theta)|$.
Fix any $0<\eta<1$ and set
```math
 E_N(\eta)=\{\theta:P_N(\theta)\ge\exp(-N^{1-\eta})\}.
```
For some $\delta>0$ depending on $D,\eta$, this set is covered
by $\exp[O_D(N^{1-\delta})]$ intervals of length
$d^{-N+O_D(\log N)}$. To see this, take
$L=\lfloor\eta\log N/(4\log d)\rfloor$ and
$\tau=[4(d^L+1)]^{-1}$. Since the Fourier-product logarithm
bounds $`-2\sum\|d^{j_i}\theta\|^2`$ from above, the number of
indices exceeding tolerance $\tau$ is $O(N^{1-\eta/2})$.
Identifying those indices costs $O(N^{1-\eta/2}\log N)$ bits
up to an absolute factor, and only short edges incident with
them can branch. Those edges' total length is
$O(N^{1-\eta/2}\log N)$. Long edges' total length is bounded
by section 2 with $L\asymp\log N$, a fixed power saving
from $N$. For all other edges the next nearest integer is
uniquely determined; a branching edge of length $g$ contributes
at most $d^g+2$ choices as in the
[Fourier entropy checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/ae771139d41371252fed1d203b3ca52b4e2a4f8f).
At the final reserved exponent, $j_k=N-O_D(\log N)$, each
nearest integer gives an interval of the claimed length.

For every $t$ with $1-\delta<t<1$, the limsup of $E_N(\eta)$ has
zero Hausdorff measure with gauge $g_t(u)=\exp[-(\log(1/u))^t]$:
the sum of the cover costs over $N$ converges. In particular each
$`H_p=\{\theta:\sum_i\|d^{j_i}\theta\|^p<\infty\}`$, $p>0$, has
zero measure for some such gauge. To include a possible zero
Fourier factor, discard a finite initial segment so that
$`\|d^{j_i}\theta\|<1/4`$ and use a countable union over all
starting indices. Then $-\log P_N$ on the tail is bounded by
a constant times the sum of squared errors, hence $O(1)$
for $p\le2$ and $O(N^{1-2/p})$ for $p>2$ by Hölder.
Take $\eta<\min(1,2/p)$. The cover proof applies to each fixed
tail since the unused initial choices contribute a fixed constant.

This is stronger than dimension zero, but still does not imply
countability. It also does not show the retained subset-sum
indicator has suitable spectral regularity, nor prove critical
density one or eventual completeness. The unresolved joint
arithmetic question is whether a frequency can repeatedly
make synchronized nearest-integer resets in independent bases.

## Exact diagnostic

The code tests the division step behind witness separation in
the concrete $3,4$ pair. For each of five tolerances $1/q$,
consecutive returns through exponent 2,048 have relative
quotient discrepancy at most $2/(q-1)$. It replays 714 exact
consecutive-return comparisons. The proof uses Matveev's
lower bound, not the recorded finite minimum gaps.

~~~js
const D=3n,B=4n, levels=[8n,16n,32n,64n,128n];
let u=1n,v=1n;const prev=new Map(), summary=[];
for(let m=1;m<=2048;m++){
  u*=D;
  while(v<u)v*=B;
  const near=v-u<=u-v/B?v:v/B;
  const err=near>=u?near-u:u-near;
  for (const q of levels) if(q*err<=u) {
    if(!prev.has(q)) prev.set(q,{hits:0,pairs:0,min:Infinity});
    const z=prev.get(q);
    if(z.hits){
      const det=near*z.u>=u*z.v?near*z.u-u*z.v:u*z.v-near*z.u;
      if((q-1n)*det>2n*u*z.v) throw Error("return difference");
      z.pairs++;z.min=Math.min(z.min,m-z.m);
    }
    z.hits++;z.u=u;z.v=near;z.m=m;
  }
}
for(const [q,z] of prev)summary.push([Number(q),z.hits,z.pairs,z.min]);
console.log(summary);
~~~
