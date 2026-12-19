# Erdős #124: exact power differences in earlier omission pairs

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
The [shifted-frame lemma](https://github.com/1337isnot1337/solved-conjectures/commit/5ce5fa53c32994c3943849170e61b199bbe0f63d)
gave a pair with distance at most a prescribed power difference.
Here the distance can be made **equal** to that difference.

Assume critical admissible mass, at least four multiplicative
classes, and $F_0(n)\ge4$ at every aligned integer cut $n>1$.
There are two fixed distinct classes, represented by bases
$a,b$ in $D$, with the following property. For any prescribed
$\epsilon>0$, there is a positive-lower-density set of anchor
exponents giving late cluster scales $y$ and close powers
$u=a^j<v=b^k$ (swap bases if needed). In any fixed tail,
every omission $N\ge3y$ forces two earlier omissions $h_1<h_2<y$
such that
```math
  h_2-h_1=v-u,\qquad h_2/h_1<1+\epsilon .
```
In particular if there are infinite omissions then their
difference set contains infinitely many of these exact
two-power differences. Under the phase construction they
number $\gg_{D,\epsilon}\log X$ up to $X$, witnessed by
omissions below $X$. This is not a finiteness theorem.

## 1. A pair tie with three distinct phase levels exists

Take the continuous log-displacement subspace as in the
[phase-rank argument](https://github.com/1337isnot1337/solved-conjectures/commit/e2ed683).
Modulo the common-displacement line this has dimension
at least two. The coordinate differences distinguish
every pair of classes. They also span the whole dual of
this quotient (a vector in their joint kernel is common).
Hence one may restrict to a generic two-dimensional
subspace of a linear section of the quotient: the class
coordinate functionals become distinct planar points,
and some three of them are noncollinear. Indeed a finite
set of nonzero differences remains nonzero on a generic
restriction, and two independent differences remain
independent. Choose a noncollinear triple of these planar
points and a fourth point.

At least one of the three side directions of the triple
has an evaluation direction perpendicular to the side
with **at least three distinct levels** among the class
points. Otherwise, for each side all points would be
either at the level of that side or at the level of the
opposite vertex. Equivalently, all three barycentric
coordinates relative to the triple would be in $`\{0,1\}`$.
They sum to one, so there could only be the three
vertices, contradicting the fourth distinct point.

Choose the classes of the side endpoints as the pair.
Orient the evaluation direction so its tied pair is
strictly above the minimum. There is now also a class
at a level different from both the minimum and the
paired level. Use a label $w$ in that class. Slightly
perturb to split all ties and scale down to a sufficiently
small fixed shape, in the attainable anchor orbit as before.
Writing $\Delta$ for the actual spread, the fixed shape
has
```math
  0\lt e=v-u\ll\Delta,\qquad w-y\gg_D\Delta,\qquad e\lt w-y.
```
The two comparisons may be made uniformly on a sufficiently
small positive-measure relative ball. In particular the
pair can be made arbitrarily narrow without making $w-y$
vanish relative to $\Delta$. The far test retains positive
lower density of good anchor exponents exactly as in the
four-label proof. For any fixed chosen ball, $e/y$ also
has a strictly positive lower bound.

## 2. Keep both parents on one side of the fold

Keep the four withheld labels and high-gap bound of the
shifted-frame lemma. Choose a high mask $z$ with
$r=N-u-z\in[7y/8,17y/8]$, and set $S=y+g$ for the low
prefix. In a frame with base remainder $x$, choose
$`q\in\{x,x-y\}`$ with folded value at least $g/2$, as
before. The remainders $q$ and $q-e$ are in $[0,S]$.
Their folded values are genuine omissions below $y$ and
have distance **exactly $e$** whenever the two remainders
lie on the same side of $S/2$.

If $r>7y/4$, start in the shifted frame $x=r-w$.
Its range lies in $(0.73y,1.125y]$. A straddle would
require $q\in[S/2,S/2+e]$, so $x$ would have to be
near $y/2$ or near $3y/2$. Neither is in range.
If $r\le7y/4$, start in the unshifted frame. The lower
midpoint is again out of range. Any straddle therefore
has $r-y\in[S/2,S/2+e]$. Move to the shifted frame:
```math
  r-w=(r-y)-(w-y)< S/2 .
```
Here $r-w$ is close to $y/2$ and is a valid choice
without adding the least label. Both shifted remainders
are below the midpoint and still have folded value at
least $g/2-e$ by the fold bound. This gives exact distance
$e$ even when the original folds were unequal but on
opposite sides. Narrowing the pair gives the same ratio
bound $1+e/(g/2-e)<1+\epsilon$.

At a fixed shape the good anchors have positive lower
density in exponent time and $e\asymp_{D,\epsilon}y$.
Greedily spacing anchors by a sufficiently large fixed
number of exponent steps makes their possible intervals
for $e$ disjoint while preserving positive lower density.
Up to scale $X$ this gives the claimed logarithmic count
if infinitely many $N$ are omitted, since for each anchor
one may take $N\ge3y$. Also, if the chosen pair has
different prime supports, any prime dividing one base and
not the other never divides $e$. In that case the omissions
cannot eventually lie in one residue class modulo that
prime. The geometric lemma does not promise that every
preassigned pair is a three-level pair.

## Exact replay

The code exercises 360,030 integer remainder positions,
including 225 frame changes for midpoint straddles.
It also checks the three-level observation on 126
noncollinear four-point subsets of a $3\times3$ grid.
These are diagnostics for the exact algebra, not the
analytic orbit hypotheses.

~~~js
let checks=0, frameChanges=0, geometry=0;
const y=9600, u=9960, v=9967, e=v-u;
for(let S=9720;S<=9725;S++)for(const w of [y+8,y+9,y+20,y+99,y+201])
 for(let r=7*y/8;r<=17*y/8;r++){
  const g=S-y;
  function choose(x){
   const fold=q=>q>=0&&q<=S?Math.min(q,S-q):-1;
   return fold(x)>=fold(x-y)?x:x-y;
  }
  let q=choose(r>7*y/4?r-w:r);
  if(2*(q-e)<=S&&S<=2*q){
   if(r>7*y/4)throw Error("outer straddle");
   q=choose(r-w);frameChanges++;
  }
  const a=Math.min(q,S-q), b=Math.min(q-e,S-q+e);
  if(Math.min(a,b)<g/2-e||Math.abs(a-b)!==e)throw Error("signed fold");
  checks++;
 }
const A=[];for(let i=0;i<=2;i++)for(let j=0;j<=2;j++)A.push([i,j]);
const det=(p,q,r)=>(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]);
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++)for(let l=k+1;l<9;l++){
 const P=[A[i],A[j],A[k],A[l]];
 let levels=0;
 for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)
  levels=Math.max(levels,new Set(P.map(p=>det(P[a],P[b],p))).size);
 if(levels===2)throw Error("two-level noncollinear quartet");
 if(levels>=3)geometry++;
}
return {checks,frameChanges,geometry};
~~~
