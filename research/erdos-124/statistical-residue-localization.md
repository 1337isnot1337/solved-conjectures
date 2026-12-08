# Erdős #124: statistical localization without a phase type bound

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
The [previous localization](https://github.com/1337isnot1337/solved-conjectures/commit/b6d4d8bbf3925014d85aba12f806b2967db18b68)
used a whole-family polynomial small-divisor bound.
This gives a different tradeoff without assuming that
bound: shorter windows at almost all logarithmic scales,
with no explicit rate of growth for their moduli.

Keep the hypotheses of the [rigid packet theorem](https://github.com/1337isnot1337/solved-conjectures/commit/ea3642fa4838b41091a2797b03f3cde569f82c2f)
(or use the exact-pair theorem with $l=2$). Assume
infinitely many omissions. Fix any finite list of
eligible moduli $Q$, an anchor base $d$ for the chosen
phase shape, and $\eta>0$. There is a finite constant
$C$ such that for all but a set of anchor indices of
upper natural density at most $\eta$, the interval
```math
 [d^n/C,Cd^n]
```
contains witnesses for the full packet difference
configuration count for **each** supplied modulus.
In particular it contains $\gg_{D,P}Q^{1-1/l}$ omitted
residues for each $Q$ on fixed eligible prime support
$P$. The analogous set of real scales has exceptional
upper logarithmic density at most $\eta$, after
enlarging $C$ by a factor $d$.

More generally, let $W(n)\to\infty$ be any prescribed
nondecreasing window allowance. There exists an
unbounded nondecreasing $`Q_*(n)`$, without an explicit
rate, such that outside a single density-zero set of
anchor indices, **all** eligible moduli $`Q\le Q_*(n)`$
have the same witnesses in
$[d^n e^{-W(n)},d^n e^{W(n)}]$.
This is statistical and does not bound the total number
of omissions, or give such windows for every scale.

## 1. A counting lemma for bad short windows

There are finitely many prescribed chart centers from
the exponent congruence argument for the finite list
of moduli. For a fixed large cutoff $J$, choose physical
shape depth $\delta=c_D(\log J)^{-A}$ as in the local
surplus comparison. The relevant orbit closures,
moduli, and phase direction are fixed. Each relative
chart ball has candidate frequency at least
$c_0\delta^r$ for some fixed $c_0>0,r$, uniformly among
the finite list of balls. Ordinary uniform
equidistribution for a rotation on its compact orbit
closure implies that in every block of some fixed
length $B=B(J,\hbox{charts})$ each chart has at least
$\rho B$ candidates, with $\rho=c_0\delta^r/2$.
There is no bound asserted for how large $B$ must be.

The [one-coordinate far-rejection estimate](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04)
gives upper natural density $O_D(J^{-1})$ for the
set of spoiled indices, uniformly in the chart.
For example, apply its explicit count to the block
$[1,L+B]$ and let $L\to\infty$ for fixed $B$:
the terms $O(L^{1-\kappa}\log L+\log L)$ are $o(L)$.

For a given chart, if the window $[n,n+B)$ has no
good candidate, charge it to all its at least
$\rho B$ spoiled candidates. Each index is charged
by at most $B$ windows, so the fraction of failing
starts among the first $L$ is at most
```math
 \#\{\hbox{spoiled indices in }[1,L+B]\}/(\rho L).
```
The factor $B$ cancels. Summing over the fixed finite
list of charts shows that the upper density of starts
which miss any chart is $O(J^{-1}\delta^{-r})$ with
constants depending on that list. Take $J$ sufficiently
large to make it below $\eta$. This does not require
any quantitative estimate for the full phase rotation
or for $B(J,\hbox{charts})$.

Every good anchor in such a window forces its packet
parents below $d^{n+B}$ and above $c_D\delta d^n$, by
the shifted-frame proof. Since omissions were assumed
infinite one may always select the higher target.
Thus $C=\max(d^B,(c_D\delta)^{-1})$ works simultaneously.
Partitioning real scales by
$[\log(d^n),\log(d^{n+1}))$ converts index density to
logarithmic density, with at most a factor $d$ added
to the enclosing window.

## 2. Let the modulus cutoff grow slowly

For each integer $j$, apply the fixed-list result
to the eligible moduli up to $j$, with exceptional
upper density less than $2^{-j-1}$ and some constant
$C_j$. Take increasing breakpoints $n_j$ so
$W(n)\ge\log C_j$ for $n\ge n_j$, and the $`j`$th
bad set has count at most $2^{-j}L$ for all
$L\ge n_j$. Set $`Q_*(n)=j`$ on $[n_j,n_{j+1})$.
For $L$ above the $`J`$th breakpoint, the bad starts
past that breakpoint have count at most
$L\sum_{j\ge J}2^{-j}$. Let $L\to\infty$ and then
$J\to\infty$. This yields one density-zero exception
set and a growing modulus cutoff, with no interchanged
uniformity assumption.

Deep common returns still prevent upgrading this proof
to a uniform statement on *every* short block: the
argument uses the density of spoiled indices, rather
than a bound on the length of every consecutive run.

## Exact replay

The following checks 177,100 finite sliding windows
and the charging inequality, including windows with
no surviving chart candidate. These are combinatorial
diagnostics, not measurements of the analytic orbit.

~~~js
let windows=0, charges=0, badTotal=0;
for(let N=25;N<=250;N+=5)for(let W=4;W<=22;W+=3)for(let c=0;c<4;c++){
 const spoiled=Array.from({length:N+W},(_,j)=>((j*13+7)%29)<3 || ((j*23+19)%97)<5);
 const candidates=spoiled.map((_,j)=>(j+c)%4===0);
 const B=Math.floor(W/4), S=spoiled.filter(Boolean).length;
 let bad=0, incidence=0;
 for(let n=0;n<N;n++){
  let good=0,count=0,chargesHere=0;
  for(let j=n;j<n+W;j++)if(candidates[j]){
   count++;
   if(spoiled[j])chargesHere++;else good++;
  }
  if(count<B)throw Error("candidate lower bound");
  if(!good){bad++;incidence+=chargesHere;}
  windows++;
 }
 if(incidence>W*S||bad*B>incidence)throw Error("double count");
 charges+=incidence;badTotal+=bad;
}
return {windows,charges,badTotal};
~~~
