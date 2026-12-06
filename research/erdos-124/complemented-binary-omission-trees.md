# Erdős #124: complemented bands give binary omission trees

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This fixes the loss from retaining a majority fold sign
at each generation in the [previous tree proof](https://github.com/1337isnot1337/solved-conjectures/commit/dc09db74a5f907ecc1e3d286acdbe401a6761e63).

**Result.** Suppose a critical admissible family has at
least four multiplicative classes and aligned surplus
$F_0(n)\ge3$ at all integers $n>1$. If the omissions $H$
of any fixed tail are infinite, then
```math
 |H\cap[1,X]|\ \ge
 \ c\log X\exp\!\left(c'
   \left(\frac{\log\log X}{\log\log\log X}\right)^{1/5}
   \right)
```
for sufficiently large $X$. There is no parity assumption
and no need for a three-parent packet. In the earlier
$l$-packet scope the tree retains all $l^k$ raw leaves
at depth $k$, losing at most a factor of two at the
final fold, instead of branching at rate $l/2$.

## 1. Two distinct raw remainders, even if the folds collide

Use [the two-shift phase construction](https://github.com/1337isnot1337/solved-conjectures/commit/e2ed683).
The four-class assumption gives enough continuous phase
rank by the six exponentials theorem. Place two different
class labels $u<v$ in a narrow pair above the cluster
minimum $y$, with $e=v-u<g/4$ and $g=S-y\gg_D\delta y$,
where $S$ is the low prefix total and the chosen shape
depth $\delta$ is fixed. The parity condition in the
earlier proof was used only to tell the folded outputs
apart; do not use it here.

Withhold the three labels of values $y,u,v$.
The high-gap argument with $F_0(n)\ge3$ leaves a good
anchor set of positive lower density and a retained high
mask gap at most $5y/4$. For an omitted $N\ge3y$, choose
a common high mask near $N-u-y$. Use the same inclusion
or exclusion of the least label of value $y$ for both
packet choices. This gives two valid low remainders
$q,q-e$ in $[0,S]$, at endpoint distances at least
$g/2-e$. The folded values are genuine omissions below
$y$. They may coincide, but the raw remainders are
different; the high masks for the two outcomes differ
only by choosing $u$ rather than $v$.

## 2. Unfold at the level of physical labels

Work down through good scales $y_1>\cdots>y_k$ spaced
as in the previous tree proof. Write $S_t$ for the
total of labels strictly below $y_t$ and
$B_t=S_{t-1}-S_t$ for the total of the band of labels
in $[y_t,y_{t-1})$ for $t\ge2$. Store a raw coordinate
$x_{t-1}\in[0,S_{t-1}]$ for each path. Its actual omitted
input at the next level is
```math
 h=\min(x_{t-1},S_{t-1}-x_{t-1}).
```
Choose packet masks for this actual $h$. Each mask $M_t$
uses only the current band, because every label in it
is at least $y_t$ and at most $h<y_{t-1}$. Its low
remainder is $q=h-M_t$.

* If $x_{t-1}=h$, set $x_t=q=x_{t-1}-M_t$.
* If $x_{t-1}=S_{t-1}-h$, use the **physical complement**
  of that mask within the current band. Then
  ```math
    x_t=x_{t-1}-(B_t-M_t)=S_t-q .
  ```

When the incoming coordinate is exactly at its midpoint
choose the first convention for that path. The two raw
versions of an output fold to the same genuine omitted
value, so the recursion can continue. At the top use
the actual root as raw input and the ordinary high mask,
without a band complement. Thus both cases simply
subtract a physical subset of labels, without signs
or unbounded prefix totals in any path identity.
The complement may contain labels withheld from the
mask construction; it is used as a physical subset of
the whole original band, not as a retained-high mask.

For two paths that first split at a given anchor, their
incoming orientation there is the same; hence their
physical mask difference consists of the two different
packet labels, with one sign or the reverse. At each
later band both paths use ordinary or complemented
subsets of that band. If their final raw coordinates
coalesce, subtract their path identities: this gives
a signed zero sum still containing the two first-split
labels, with all later labels strictly below the split
scale and no label reused across bands. As before,
the class of either first-split label cannot cancel
inside itself, because its entire lower label mass is
less than that label. A minimal zero block through
the label therefore mixes independent classes.

Use the [quantitative bad-anchor count](https://github.com/1337isnot1337/solved-conjectures/commit/9dcd08af4be5b1bd7e588c6a3929b235c13a4f71)
unchanged: the number of terms remains $O_D(k)$ in a
group of span $O_D(k)$ and a mixed projective tuple
fixes the first-split anchor. Its bound remains
$\exp(O_D(k^5\log(k+2)))$. Outside that set all
raw leaves are distinct. Folding only at the final
count is at most two-to-one (the prefix total $S_k$
is common to the group). In the binary case that
gives $2^{k-1}$ genuine distinct terminal omissions,
all in the interval from the last anchor. Even if
some intermediate omissions repeat, both paths may
be expanded: their raw orientations and band masks
are what the noncoalescence test tracks. The same
argument gives at least $l^k/2$ final omissions for
larger fixed packets.

Choose $k$ and pack the disjoint terminal intervals
as in the growing-depth proof. With $2^{k-1}$ replacing
the majority-pruned tree count, this proves the
displayed lower bound at surplus 3 and with no
parity condition. It still does not handle aligned
surplus 1 or 2, fewer than four classes, or show
that an infinite omission set is impossible.

## Exact replay

The finite diagnostic checks 1,412,574 raw-coordinate
identities and 834,220 synthetic tree children, up to
19,683 raw leaves. The synthetic check varies the
incoming orientation and mask, and tests noncoalescence
of class vectors. It does not test the analytic orbit
or unit-equation bound.

~~~js
let algebra=0, children=0,maxLeaves=0;
for(let S=81;S<=117;S++)for(let B=91;B<=129;B+=2)for(let M=0;M<=B;M+=3)for(let q=0;q<=S;q+=2){
 const h=q+M;
 if(h>(B+S)/2)continue;
 if(h-M!==q||(B+S-h)-(B-M)!==S-q)throw Error("raw coordinate");
 algebra+=2;
}
for(let trial=0;trial<256;trial++){
 const depth=3+trial%7,l=2+trial%2;
 let roots=[Array(l).fill(0n)], seed=trial+1;
 function bit(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;}
 for(let t=0;t<depth;t++){
  const v=10n**BigInt(depth-t), S=new Set(), next=[];
  for(const A of roots){
   const reflected=bit(), Z=A.map(()=>BigInt(bit())*2n*v);
   for(let j=0;j<l;j++){
    const H=A.map((x,i)=>{
     const M=Z[i]+(i===j?v:0n);
     return x-(reflected?3n*v-M:M);
    });
    const key=H.join(",");
    if(S.has(key))throw Error("raw collision");
    S.add(key);next.push(H);children++;
   }
  }
  if(next.length!==l*roots.length)throw Error("lost branch");
  roots=next;
 }
 maxLeaves=Math.max(maxLeaves,roots.length);
}
return {algebra,children,maxLeaves};
~~~
