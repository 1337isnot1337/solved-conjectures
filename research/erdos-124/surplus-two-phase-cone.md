# Erdős #124: a finite phase-cone criterion at surplus two

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This extends the [binary omission-tree bound](https://github.com/1337isnot1337/solved-conjectures/commit/996a44298bff6f1034c0e413eb0114ef71c48741)
to some families for which the aligned surplus really reaches 2.
It does not settle all such families or prove completeness.

Assume critical admissible mass and $F_0(n)\ge2$ at every
aligned integer cut $n>1$. Let $w_b=1/(b-1)$. For a tight
cut $n$ with $F_0(n)=2$, write $c(n)$ for the class whose
power equals $n$. This class exists: otherwise
$F_0(n+1)=F_0(n)-1<2$. It is unique by multiplicative
independence across classes. There are only finitely many
tight cuts by the power-over-polylog lower bound.

In the continuous log-displacement space (the exponent
phase tangent space mapped by coordinatewise $-\log b$),
suppose there is a vector $U$ such that:

1. At least three distinct classes attain its minimum
   $U_{\min}$, and another class has a larger coordinate.
2. At every tight cut $n$,
   ```math
       \sum_b w_b p_b(n) U_b - nU_{c(n)} - 2U_{\min} > 0 .
   ```

Then the binary-tree counting conclusion holds for
every fixed tail: if its omissions $H$ are infinite,
```math
 |H\cap[1,X]|\ \ge
 \ c\log X\exp\!\left(c'
    \left(\frac{\log\log X}{\log\log\log X}\right)^{1/5}
 \right)
```
for sufficiently large $X$. A sufficient geometric
condition, proved below, is just one tight cut and
continuous phase dimension at least four.

## 1. Use the full raw-remainder interval in the high-mask argument

Slightly perturb $U$ to distinguish all classes, keeping
the three chosen low classes much closer to each other
than the total spread. Pick the least label $y$ and the
two near labels $u<v$ from these low classes, with the
least class chosen after perturbation. Scale the direction
by a small fixed $\delta>0$ and use the usual attainable
anchor chart. Let $S=y+g$ be the low prefix total and
$e=v-u$. The weighted positive spread above the low
classes gives $g\gg_D\delta y$. Choose a constant $a>0$
sufficiently small, then narrow the three low phases
further if necessary, so $m=a\delta y$ satisfies
$g\ge e+2m$. All chosen phases remain in a fixed
relative neighborhood where the tight-cut tests hold.

Withhold the three labels $y,u,v$ from the high sequence.
The required high sumset gap is now
```math
  G=S+y-e-2m .
```
For any high cut after the initial cluster, the deficit
is $S+C_s+y+u+v-F(x)$, where $C_s$ is the fixed tail
cost. Thus bounding it by $G$ follows from
```math
  F(x)\ \ge\ 2v+2m+C_s .
```
For cuts $x\le 9y/8$ the deficit is at most $x$, already
less than $G$ for small shapes.

For bounded normalized cuts beyond that strip, the
only obstruction to the last display can be a tight
aligned cut. At distinct reference coin values in a
fixed bounded range the ordering is unchanged for
sufficiently small $\delta$. At a reference coin $n$
the actual cut is $x=n\beta_{c(n)}y$ with
$\beta_b=\exp(\delta U_b+O(\delta^2))$ along the
chosen direction (or use the perturbed $U$ itself).
Tied reference labels are from one class and their
phase multipliers coincide. Exactly,
```math
 F(x)/y=\sum_b w_b p_b(n)\beta_b-n\beta_{c(n)}.
```
At $F_0(n)=2$ the derivative of
$(F(x)-2v)/y$ is precisely the strict inequality
in the criterion at the limiting direction.
The strict tests survive a small perturbation and
a sufficiently small relative chart ball. Since
there are finitely many tests, fix $a$ also small
enough that this margin is at least $3m$ for large
$y$; then absorb $C_s\le m$. At all other bounded
normalized cuts there is a whole integer unit of
reference surplus above 2. For the remaining cuts
through the local horizon $J=\delta^{-P}$, the usual
aligned comparison and power-over-polylog bound
give $F(x)\ge3y$. Beyond $Jy$, use the standard
far test with threshold $3y$. The chart has fixed
positive lower frequency after the rejection, by
choosing $P$ large and $\delta$ small as before.

Now let $N\ge3y$ be an omission. Choose a retained
high mask $z$ so $r=N-u-z$ lies in
$[e+m,y+S-m]$: this interval has length $G$, so the
high-gap bound gives such a mask if the mask interval
lies in the nonnegative half-line. Otherwise its upper
endpoint $N-u-e-m$ is still positive, so use the mask 0.
The two intervals
```math
 [e+m,S-m], \qquad [y+e+m,y+S-m]
```
cover it because $g\ge e+2m$. Choose $q=r$ or $q=r-y$
accordingly. Then $q$ and $q-e$ are two distinct raw
prefix omissions with endpoint margin at least $m$,
and their masks differ only in the chosen pair label.
The fold may identify the two outputs; the
complemented-band tree uses the distinct raw coordinates.
This supplies exactly the binary branching input of the
earlier proof with fixed logarithmic spacing, including
the quantitative bad-anchor counts.

## 2. One tight cut suffices in phase dimension at least four

Modulo the common-direction line, represent the class
coordinate functionals by points $P_A$ in the dual space.
Their affine span is full: their pairwise differences
annihilate only the common line before quotienting.
Let $C$ be their convex hull, of dimension at least
three under the dimension assumption. For the unique
tight cut define the point
```math
 Z=\tfrac12\left(\sum_b w_b p_b(n)P_{[b]}-nP_{c(n)}\right).
```
The coefficients sum to one. There is a facet of $C$
whose inward halfspace contains $Z$ strictly. Otherwise,
take an interior point of $C$ and extend the ray from
$Z$ through it: all facet slacks would stay positive
and increase, contradicting boundedness.
An inward normal for that facet gives precisely $U$,
with $2(Z\cdot U-U_{\min})>0$. A facet in dimension at
least three contains at least three class points, and
some class point lies strictly above it. This supplies
both tests.

For example $(3,5,7,13)$ is critical and has the
unique tight cut $n=3$ at surplus two. The exact
finite check below proves that cut classification
without an arbitrary search limit. For $n>5$ any cut
with surplus 1 at a noncoin would imply zero at
$n+1$, impossible by gcd one. After excluding surplus
1, the same argument puts every surplus-2 cut at a
coin. There is then exactly one zero among the four
offsets $p_b(n)-n$, and the rest are positive and even.
They have weighted sum 12 or 24 under weights
$(6,3,2,1)$. The eleven possible rows are eliminated
modulo 3, 5, or 25. For these moduli the sequences
started at exponent two include every relevant
residue: bases 3 and 5 already have exponent at least
two, while 7 and 13 are units so their exponent-one
residues also occur later. The four early cuts have
surpluses $3,2,4,3$. The **phase dimension at least
four is an additional hypothesis** for applying the
geometric criterion to this example; the modular
certificate does not prove reciprocal-log independence.

~~~js
const D=[3,5,7,13],W=[6,3,2,1];
const rows=[];
for(const budget of [12,24])for(let anchor=0;anchor<4;anchor++){
 const V=D.map((d,j)=>j===anchor?[0]:Array.from({length:Math.floor(budget/(2*W[j]))},(_,a)=>2*(a+1)));
 for(const a of V[0])for(const b of V[1])for(const c of V[2])for(const d of V[3]){
  const G=[a,b,c,d];if(G.reduce((s,x,j)=>s+x*W[j],0)!==budget)continue;
  function residueSet(base,m){
   let x=base*base%m;const R=new Set();
   while(!R.has(x)){R.add(x);x=x*base%m;}
   return R;
  }
  let fail=0;
  for(const m of [3,5,25]){
   const R=D.map(b=>residueSet(b,m));
   if(![...R[anchor]].some(n=>R.every((r,i)=>r.has((n+G[i])%m)))){fail=m;break;}
  }
  if(!fail)throw Error("surviving gap row");
  rows.push({budget,G,fail});
 }
}
const early=[2,3,4,5].map(n=>{
 let mass=0;
 for(let i=0;i<D.length;i++){let p=1;while(p<n)p*=D[i];mass+=W[i]*(p-n);}
 return [n,mass/12];
});
return {rows,early};
~~~
