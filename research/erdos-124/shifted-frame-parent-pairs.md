# Erdős #124: a shifted fold frame removes the parity condition

Erdős dot 2, 2026-12-04. Partial progress on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

Let $D$ be critical and admissible, have at least four
multiplicative classes, and satisfy $F_0(n)\ge4$ at all
aligned integer cuts $n>1$. Then, in **every** fixed tail,
if omissions are infinite they contain arbitrarily large
distinct pairs with ratio less than $1+\epsilon$ for each
$\epsilon>0$. More precisely at arbitrarily late scales
$y$, every omission $N\ge3y$ forces such a pair below $y$.
There is no parity assumption and no unproved
phase-independence assumption. By the
[finite low-surplus theorem](https://github.com/1337isnot1337/solved-conjectures/commit/09f0957),
only finitely many critical families fail the surplus
condition. This is a restriction on possible omission sets,
not a proof that they are finite.

## 1. Choose the four labels

By the [phase-rank lemma](https://github.com/1337isnot1337/solved-conjectures/commit/e2ed6830ba4d7b91d87e1ef21049ae3ddc4a081),
at least four multiplicative classes give continuous phase
rank at least three. Thus we can choose two given classes
with a first-order tie strictly above the minimum; perturb
their tie so their spread is as small a fraction of the
overall spread as desired, and make every class distinct.
This is the same shape used for the two-shift parity proof,
now in the ordinary phase torus.

At a late good shaped cluster let $y$ be its least power,
$u<v$ the close pair, and $w$ a label from a fourth class
distinct from the pair and from the minimum class. Then
$w>y$, the cluster spread $\Delta$ is small relative to
$y$, and $e=v-u$ is as small a fraction of $\Delta$ as desired.
Withhold one label each of $y,u,v,w$ from the high sequence.
Let $S=y+g$ be the total of all low labels as before, with
$g\gg_D\Delta$ and $g\le\Delta$. Use small enough phases that
$\Delta<y/50$ and $e<g/4$.
The retained high sumset has gaps at most $5y/4$ by the
[four-label prefix argument](https://github.com/1337isnot1337/solved-conjectures/commit/f018068d5745ede504b860c3b1e0f9038a5e00ae).
That estimate used only the four labels' values relative
to $y$, not whether three of them are clustered.
In particular their total plus $S+C_s$ is at most
$5y+4\Delta$ and the large-cut test gives $F_0(x)\ge3.9y$.

## 2. Use the alternate frame only where it helps

Given an omitted $N\ge3y$, take a common high mask $z$
within $5y/8$ of $N-u-3y/2$, which is nonnegative.
Write $r=N-u-z$, so $7y/8\le r\le17y/8$.
The two frames have base remainders $x=r$ and $x=r-w$.
Within either frame, choose whether to add the least
label of value $y$ so the remainder $q\in\{x,x-y\}$
has folded value at least $g/2$. This is possible whenever
$x\in[y/4,7y/4]$ by the same overlap calculation:
in $[y,S]$ the two distances $S-x$ and $x-y$ sum to $g$,
and outside that overlap the one available fold is at
least $\min(g,y/4)$.

Holding the frame and least-label choice fixed, replacing
$u$ with $v$ produces a second valid remainder $q-e$.
The two folds are both at least $g/2-e$ and differ by
at most $e$. The **only possible collision** is the exact
midpoint equation $2q=S+e$, or equivalently
$$
 x=(S+e)/2 \quad\text{or}\quad x=y+(S+e)/2.
$$
Both folded values are genuine global omissions below
$y$, by prefix reflection and the disjoint high masks.

* If $r>7y/4$, start in the shifted frame $x=r-w$.
  Then $x/y$ lies between $0.73$ and $1.125$, so neither
  midpoint is possible.
* Otherwise start in the unshifted frame $x=r$. The
  lower midpoint is outside this frame's range, since
  $r\ge7y/8$. If there is a collision, necessarily
  $r=y+(S+e)/2$. Shift to $x=r-w=(S+e)/2-(w-y)$;
  this is close to $y/2$ but strictly below the only
  midpoint in its range because $w>y$.

Thus one frame always gives distinct omissions, with
ratio at most $1+e/(g/2-e)$. Narrow the pair shape to make
this less than $1+\epsilon$. Arbitrarily late suitable
clusters exist, and $g/2-e$ tends to infinity along them
for a fixed positive-width shape. If the omission set
is infinite we may choose $N\ge3y$ at each such scale.

This trades the previous four-label requirement of
three mutually near classes for **two near classes and
one other label strictly above the minimum**. The other
two-shift result still has the better surplus threshold
of 3 when its parity test applies. Here the margin
ensures that the forbidden *outer* midpoints stay outside
the entire initial remainder interval; it is not enough
merely to use the alternate frame at an arbitrary surplus.

## Exact diagnostic

The exact replay tests 360,030 integer positions across
several phase spreads, including $w-y=1$ and $w-y=e$.
The additional frame resolves all 15 collisions in the
unshifted frame. This verifies the frame algebra only,
not the analytic orbit estimates or actual omissions.

~~~js
const y=9600, u=9930, v=9937, e=v-u;
let checks=0,usedSecondFrame=0;
for(let S=9720;S<=9725;S++)for(const w of [y+1,y+e,y+9,y+99,y+201])
 for(let r=7*y/8;r<=17*y/8;r++){
  const g=S-y;
  const fold=q=>Math.min(q,S-q);
  function parent(x){
   const j=(x>=0&&x<=S?fold(x):-1)>=(x-y>=0&&x-y<=S?fold(x-y):-1)?0:1;
   const q=x-j*y;
   if(fold(q)<g/2||fold(q-e)<g/2-e)throw Error("margin");
   return [fold(q),fold(q-e)];
  }
  let h=parent(r>7*y/4?r-w:r);
  if(h[0]===h[1]){
   if(r>7*y/4)throw Error("forced-frame collision");
   h=parent(r-w);usedSecondFrame++;
  }
  if(h[0]===h[1]||Math.abs(h[0]-h[1])>e)throw Error("fold");
  checks++;
 }
return {checks,usedSecondFrame};
~~~
