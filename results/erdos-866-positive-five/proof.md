# When five positive integers have all their pair sums in a set

Let $F_1=1$, $F_2=2$, $F_{i+2}=F_i+F_{i+1}$ and $`z(n)=\#\{i:F_i\le n\}`$.
For $A\subseteq[1,2n]$ a **witness** means five distinct positive integers with
all ten pair sums in $A$. The sums may coincide. The five integers need not be in $A$.
Intervals in this proof contain integers.

**Theorem (Erlbacher's C3).** For every $n\ge13$ the largest size of a set
without a witness is $n+z(n)$. Thus in the surplus convention of C3, $h_5(n)=z(n)+1$.

The cutoff cannot be lowered. At $n=12$, remove $3,9,11,12,15,17$ from
$[1,24]$. All $18=12+z(12)+1$ remaining labels together avoid a witness.
The function `boundary` in [crosscheck.cpp](crosscheck.cpp) checks each
increasing positive quintuple whose two largest members sum to at most 24.

The proof of the exact starting point uses [a finite verifier](verify.cpp).
The [last section](#structure-without-computation) gives a separate, computation-free
proof for all sufficiently large $n$ and identifies all extremizers in that range.
See the [source record](prior-art.md) for the earlier bounds, methods and conventions.

## The role of the even labels

Put $`E=\{a:2a\in A\}`$, and let $d$ count the missing odd numbers of $[1,2n]$.
The surplus $|A|-n$ is $|E|-d$. Call $a\lt b\lt c$ in $E$ a triangle if
$a+b>c$. The three integers

```math
 x=a+b-c,\qquad y=a+c-b,\qquad v=b+c-a
```

are strictly increasing, have the same parity and have pair sums $2a,2b,2c$.
They are all positive precisely for a triangle. Conversely, three distinct positive
integers of the same parity give such a triangle by halving their pair sums.

Any five integers have three of one parity. Consequently a triangle-free $E$
suffices to avoid witnesses. In increasing order $e_1,\ldots,e_t$ this condition
is equivalent to $e_{i+2}\ge e_{i+1}+e_i$ at every step, since the two largest
preceding terms have the largest sum. It implies $e_i\ge F_i$.
Taking all odds and the even labels $2F_i\le2n$ gives the lower bound
([Erlbacher, Theorem 1.5](prior-art.md)).

**Extension rule.** Suppose $x,y,v$ are as above and $u\in E$.
Try the two additional integers $u-w,u+w$ for $w>0$ making both of parity
opposite to $x$. Within that parity, a missing odd value $p$ blocks at most
three choices, since $w=|p-u-j|$ for some $`j\in\{x,y,v\}`$.
If all the proposed summands are positive and the cross sums lie in an interval
with at most $D$ odd holes, $3D+1$ choices suffice.
In particular, in a set without a witness, for $H=6d+3$ we have

```math
 u\in E,\quad u\ge H,\quad a+b>c
 \quad\Longrightarrow\quad b+c-a>2n-u-H. \qquad (1)
```

Indeed the opposite inequality permits all $1\le w\le H-1$ of the required parity.
The pair sums within the two groups are already present. The parity choice
ensures distinctness between groups.

## A smallest failure and its last labels

Suppose $n\ge13$ is the least failure. By discarding labels take $|A|=n+z(n)+1$.
Reflect to $`X=\{2n-a:a\in A\}`$, retaining zero. A witness is equivalent to five
distinct **integers bounded above by** $n-1$ with pair sums in $X$, by sending
each summand $b$ to $n-b$. There is no lower bound on the reflected summands.

Write $X_j=X\cap[0,2j-1]$ and $s_j=|X_j|-j$. For $n-j\ge13$, applying minimality
to $A\cap[1,2(n-j)]$ gives

```math
 s_j\ge1+z(n)-z(n-j). \qquad (2)
```

For $n-j\lt13$ the trivial upper bound on the complementary prefix gives
$s_j\ge1+z(n)-(n-j)$. The [finite checks below](#reproducing-the-finite-steps)
exclude every $13\le n\le64$. Henceforth $n\ge65$.

Set $L=\lfloor(n-32)/2\rfloor$ and $m=n-L$. Then $L\ge16$, and $s_j\ge1$
for every $1\le j\le m$. In particular $0,1\in X$ and $n\in E$.
Also $s_m\ge2$ because $L\lt n/2$ and the next distinct Fibonacci value is
at most twice the previous one.

**Terminal bound.** Let $k$ be the number of even labels in $X_m$ and $s=s_m$.
Then either $k\le4$, or
```math
 s\le3,\qquad k+s\le9.
```
In either case $X_m$ misses at most five odd labels.

To see this, use the following two finite facts, proved by the verifier.

1. In $X_{23}$ the even count $k_0$ is at most eight, $s_{23}\le3$, and
   $k_0+s_{23}\le9$.
2. A fifth even label $2M$ cannot first appear at $23\le M\le103$.
   If the first 23 pairs already contain at least five evens, the first later
   even cannot appear at such an $M$ either. Both assertions refer to $M\lt m$.

Here is why larger indices need no computation. In both cases the even halves
through $M$ include $0,M$. Since $M\lt m$, the permissible upper bound satisfies
$n-1\ge\max(64,2M-32)$. With $K$ even labels through $2M$, at most $K-1$
odd labels are absent through $2M+1$ by (2). Apply the extension rule in
reflected coordinates. The three integers $x,y,v$ and the split pair may be
negative, provided all are at most $n-1$ and all cross sums are between $1$ and $2M+1$.

* If $2M$ is the fifth even and $M\ge104$, choose three halves
  $a\lt b\lt c$ in one closed half of $[0,M]$. Their span $p=c-a$ is at most
  $M/2$. Among $0,a,c,M$ choose $u$ nearest to $M-b$. Successive gaps are at most
  $M-p$, so $|b+u-M|\le(M-p)/2$. Hence
  $`\min(x+u,2M-v-u)=M-p-|b+u-M|\ge M/4\ge26.`$
  Also $v\le3M/2$ and $u+26\le M+26$, both at most $2M-32$.
  The 13 eligible choices up to 26 outnumber the blocks from four missing odds.
* If $2M$ is the first later even after $k_0\ge5$ and $M\ge104$, take
  any three halves in $[0,22]$ and $u=M$. We have $x\ge-22$, $v\le43$,
  and $M+50\le2M-32$. All 25 eligible choices up to 50 are in range.
  There are at most $k_0\le8$ missing odds.

Thus if $k\ge5$ all the evens in $X_m$ already occur in $X_{23}$.
Consequently $k=k_0$ and $s\le s_{23}$, which gives the bound.
For $k\ge5$ the number of odd holes is $k-s\le9-2s\le5$.
For $k\le4$ it is at most two.

## From the terminal bound to the exact formula

Let $E_0=E\cap[1,L]$, with $\ell=|E_0|$. It contains no triangle.
Indeed use $u=n$ and $1\le w\le32$ in the extension rule. For a triangle in
$E_0$, $x\ge1$ and $v\le2L-3$. Thus all cross sums are at least
$n+1-32\ge2L+1$ and at most $n+32+2L-3\le2n-3$.
In this terminal segment only five odd labels at most are missing.
The 16 choices of the required parity suffice.

Write $z=z(n)$. Since $|E|=z+1+d$, we have

```math
 \ell=z+1+d-k,\qquad \ell\le z(L)\le z-1,\qquad
 d\le k-2\le5,\qquad \ell\ge z+1-s.
```

The final inequality uses $d\ge k-s$. We now find a smaller anchor.
For $z\ge9$ the following bounds hold.

| Missing odds $d$ | Lower bound on $\ell$ | Lower bound on $\max E_0$ | $H=6d+3$ |
| --- | --- | --- | --- |
| 0 | 6 | 13 | 3 |
| 1 to 3 | 7 | 21 | at most 21 |
| 4 or 5 | 8 | 34 | at most 33 |

For $k\le4$ use $\ell\ge z+d-3$. Otherwise $\ell\ge z-2$.
For $d\ge4$ we also have $2\ell\ge2z+2+d-(k+s)\ge2z+d-7$
when $k\ge5$. Thus $\ell\ge8$ in the last row. The third column follows
from triangle-freeness and the Fibonacci lower bounds.

Take the first $u\in E_0$ with $u\ge H$. We claim $B=u+H\lt 2n/3$.
For $d\le3$, $B\le L+21\le n/2+5$. Otherwise $L\ge34$, so $n\ge100$
and $z\ge10$. The same count then gives $\ell\ge9$, hence $L\ge55$ and
$n\ge142$. Now $B\le n/2+17\lt2n/3$.

There are more than $z$ terms of $E$, so there is a first consecutive triangle
$a,b,c$. By (1), $b+c-a>2n-B$. Since $c\lt a+b$, this implies
$b>n-B/2>B$. If there were a next term $f$, the triple $b,c,f$ would also
be a triangle, since $b>n/2$. Yet $c+f-b\le2n-b\lt2n-B$, contrary to (1).

The first triangle therefore ends at the last term. Deleting that term leaves
a triangle-free sequence of length $z+d$, forcing $d=0$. In this case $H=3$,
so $u$ is among the first three terms. The third-last term $a$ is at position
$z-1\ge8$, whence $a\ge u+3=B$. This contradicts $b+c-a>2n-B$ and
completes the proof.

## Reproducing the finite steps

Run [verify.cpp](verify.cpp) with a C++20 compiler supporting unsigned 128-bit
integers. The search operates only on integers. The following describes every
discard rule.

* **Small cases.** For each $13\le n\le64$, reveal the two membership bits
  at $2j-2,2j-1$ for successive $j=1,\ldots,n$. Apply (2) or its trivial
  replacement for $n-j\lt13$. Stop a branch on completing a reflected witness.
  No branch reaches the end.
* **The 23 pairs.** Repeat through $j=23$ requiring only $s_j\ge1$ and using
  summand cap 64. The surviving counts at surpluses 1, 2, 3 are respectively
  52,152, 5,931 and 251. Each survivor satisfies the first finite fact.
* **Witness detection.** When a label $J$ is inserted, any newly completed
  witness $a\lt b\lt c\lt p\lt q$ uses $p+q=J$, its largest sum.
  Necessarily $b>0$ since $a+b\ge0$. The function `completes` tries every
  $p\ge3$ with $p\lt q$ and $q$ within the cap. It intersects the label
  set shifted down by $p,q$ for possible $b,c$, then requires $b+c$
  present. A bit at $t$ with $0\le t\lt2b$ in the final fourfold intersection
  represents $a=t-b$. The shifts $0,c-b,p-b,q-b$ check exactly its four edges.
  The largest label index is 127. All shifts are below 128.
* **A new even.** For $23\le M\le103$ enumerate the 4,413,960 lists
  $0=e_0\lt e_1\lt e_2\lt e_3\lt e_4=M$. Separately, append $M$ as the
  next half to each 23-pair survivor with at least five evens
  (2,375,244 cases over the same range of $M$).
  Write $K$ for the list size and start with the already known odd holes,
  empty in the first enumeration. Use the cap $\max(64,2M-32)$.
* **Branching on holes.** For each triple and each half $u$ in the list, try
  $u\pm w$ of parity opposite to the triple, with
  $`1\le w\le\min(x+u-1,2M+1-v-u,\mathrm{cap}-u),\qquad v\le\mathrm{cap}.`$
  When the upper limit is at least $6(K-1)+2$, the extension rule alone
  rules out the list. Otherwise take any such witness whose six cross sums
  miss the current holes. Every avoiding completion must delete at least
  one of those six labels. Branch over these deletions except for labels
  already fixed as present. At most $K-1$ holes are allowed. There must be
  strictly fewer than $i$ holes below $2e_i$ for $1\le i\lt K$, since exactly
  $i$ evens precede it and the surplus there is positive. If no unblocked
  witness exists, the check fails. All branches close.

## Structure without computation

For sufficiently large $|E|$, every witness-free $A$ of size at least $n$
has triangle-free $E$. In particular for all sufficiently large $n$ the
extremizers are **exactly** the sets consisting of all odds and twice a
triangle-free set of size $z(n)$.

Here is a direct argument. In any interval of length $T$, a witness-free
set of halves has $o(T)$ elements, uniformly in the position of the interval.
Otherwise fix a positive density and pass to arbitrarily long such intervals.
A set of $r$ of their integers has $\binom r2$ positive differences counted
with multiplicity. Excluding any three shifts costs at most $3r$ pairs.
Thus at positive density one can choose an unused positive shift whose
intersection with the set still has positive density, bounded below in terms
of the old one. Iterate four times, each time intersecting the current set
with its translate down by the chosen shift. A remaining point $q$ has
$q$ plus every subset sum of the four distinct shifts in $E$.
The five numbers $q+2h$, for $h$ zero or one of the shifts, give a positive
witness. This is the classical iterated-intersection argument.

Now take $t=|E|$ tending to infinity. Since $d\le t$, the intervals of length
$H=6d+3$ contain $o(t)$ halves, by enlarging them to length $6t+3$.
Take the first $u\ge H$ in $E$. All but $o(t)$ halves are at least $u+H$,
by applying this observation below $H$ and from $u$ to $u+H-1$.
Let $p\lt q\lt r$ be the last three. By (1) they cannot form a triangle,
since $q+r-p\le2n-u-H$. Thus $p+q\le r$, and every triple $a\lt b\lt c$
has $b+c-a\le q+r-1\le2n-p-1$. Again (1) excludes a triangle.

For $|A|\ge n+z(n)$ one has $t\ge z(n)$, which tends to infinity.
Triangle-freeness forces $t\le z(n)$, hence equality and $d=0$.
The initial construction proves the converse.
