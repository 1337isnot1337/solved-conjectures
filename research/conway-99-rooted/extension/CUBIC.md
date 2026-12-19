# Signed rows at the six double contacts

**Conditional result for [#1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Work at minimum $178/9$ in a putative Conway graph. The two equations below apply to every surviving pair $h,n$. In the subcase with no triple contacts and no edge between double contacts, a second signed support must induce a **cubic bipartite graph on twelve vertices**. Its incidences constrain every row, including the third fibre. We do not assume a grid or an automorphism.

Use the [triangle and cycle](README.md#how-to-encode-both-markings), the [two fields](THIRD.md#the-two-fields) and the [signed convention](ROWS.md). Thus $`T=\{a,b,p\}`$ is the triangle, $`F=S\cup U`$ its first two fibres split by sign, $G$ its third fibre, $`W=C\cup R`$ the cycle and $Y$ the other 66 sites including $G$. On $Y$ let $c,r$ count neighbours in $C,R$ and $`g=1_G`$. The signed fields are $`w=1_C-1_R`$, $`f=1_S-1_U`$ and $`d=c-r`$ on $Y$, extended by zero.

## Two more row tests

Let $Z_+$ be the three sites of $Y$ with $c=2$, each labelled by the index it misses in $C$. Define $Z_-$ dually using $r=2$. There is one site per label since each same-side pair already has one common neighbour in $W$ and none in $F$. Let $n$ count the triple contacts, precisely the elements of $`G\cap(Z_+\cup Z_-)`$, and let $e$ count the edges induced by the six sites.

For $y$ in $Y$, counting walks into $C,R$ and subtracting the contributions through $F$ and $W$ gives

```math
\sum_{v\in Y\cap N(y)}c_v=4+g_y-2c_y-r_y,\qquad
\sum_{v\in Y\cap N(y)}r_v=4+g_y-c_y-2r_y .
```

At a site of $Z_+$ we have $r=g$, so all its neighbours in $Y$ have $c=0$ and their total $r$ is $2-g$. This and its dual allow only edges between opposite pure doubles. The two ends must have the same missing index $i$. Indeed the positive end already has two common neighbours with $R_i$ in $W$. The negative end must therefore miss $R_i$. In particular these edges form a matching.

Set

```math
z=1_{Z_+}-1_{Z_-},\qquad b'=3z-d,\qquad
t=Az+d-2z-2w-f .
```

Below write $B_+,B_-$ for the positive and negative supports of $b'$. The vectors $b',t$ are centred. We have

```math
\begin{aligned}
At&=-3t+2b', & Ab'&=3t+2b',
\\ \Sigma t&=-5t+4b', & \Sigma b'&=6t+5b',
\\ \|b'\|^2&=18+6n, & \langle t,b'\rangle&=-6(n+e), &
\|t\|^2&=12+14n+10e .
\end{aligned}
```

Indeed the adjacency identities follow by substitution from $`Ad=3f+6w-d`$, $`Aw=f-2w+d`$, $`Af=-2f+4w+2d`$ and $`A^2z=12z-Az`$. Use $`z^\mathsf Td=12-n`$, $`z^\mathsf TAz=-2e`$ and $`d^\mathsf TAd=-36`$ to obtain the norm of $b'$ and $`(b')^\mathsf TAb'=36-6n-18e`$. Now take inner products in the two equations and use symmetry.

## The twelve sites when $n=e=0$

Assume $n=e=0$ for the rest of this note. There are twelve sites in $Y$ with $c=r=1$ by counting all opposite pairs in $W$. Each side of $W$ has 24 contacts with $Y$. Thus six sites see $C$ alone once, six see $R$ alone once, and 36 miss $W$. Now $b'$ has unit entries on each sign support. The nine members of $B_+$ are $Z_+$ and the six single contacts with $R$. Interchange the roles for $B_-$.

The field $t$ vanishes on $T,W$, on both $Z$ triples and on the twelve sites with $c=r=1$. For example $Az=2w$ on $W$ and a site with a contact on each side sees neither triple. On $S$ the value is the number of neighbours in $Z_+$ minus one. That number is at most two by the five remaining walks into $C$ from a member of $S$. On a single contact with $R$ the formula is the same and the walk budget is $3+g$. The reversed signs give the other two cases. The only remaining positions miss $W$ in $Y$. There $b'=0$. A magnitude at least two would require opposite mass at least six by the equation for $At$. This is impossible since a centred integral vector of squared norm twelve with such an entry has mass at most five of either sign. Consequently $t$ has two unit sign supports $X_+,X_-$ of size six each. Put $`X=X_+\cup X_-`$.

### Disjointness from the eighteen sites

The sum of $t$ on each of $B_+,B_-$ is zero. For example each member of $Z_+$ sees two of the six single contacts with $R$, by the two walk budgets and $e=0$. Write $`k_\pm=\lvert B_\pm\cap X_+\rvert=\lvert B_\pm\cap X_-\rvert`$.

Pairs of $X_+$ have at most 30 common-neighbour incidences in all. Each member of $X_-$ sees at least five, one or three sites of $X_+$ according as it lies in $B_+,B_-$ or neither, by the equation for $At$. Each member of $`B_+\setminus X`$ sees at least two. Thus

```math
30\ge 10k_++3(6-k_+-k_-)+(9-2k_+)
=27+5k_+-3k_- .
```

The sign-swapped inequality together with this one forces $`(k_+,k_-)`$ to be $(0,0)$ or $(1,1)$.

Suppose both are one. There is just one spare incidence in either count. An internal edge in $X_-$ increases the lower bound by at least $1+3$ from its two endpoints. Hence both sign sets are independent. The bipartite degrees on each side are exactly $5,1,3,3,3,3$, and every member of $`B_+\setminus X`$ sees exactly two members of $X_+$.

Denote the high and low degree points of $X_+$ by $x,y$ and those of $X_-$ by $x',y'$. Each ordinary degree-three point of $X_-$ has to see the unique site missed by $x'$, or else it would share three neighbours with $x'$. The missed site therefore has degree at least four and is $x$. Thus $y$ sees $x'$, $x$ sees $y'$, and each ordinary site of $X_+$ shares two neighbours in $X_-$ with $x$.

Now $x,y'$ lie in $B_-$ and $y,x'$ in $B_+$. From $Ab'=3t+2b'$ the minimum numbers of neighbours in $`B_+\setminus X`$ for $x,y$ and each ordinary member of $X_+$ are respectively $2,4,2$. These use all fourteen incidences. Each of the two exterior witnesses containing $x$ must pair it with $y$, since $x$ already has two common neighbours with every ordinary site. The other two witnesses containing $y$ use ordinary sites. Hence three of the seven witnesses pair two ordinary sites. But among those four ordinary sites, $x'$ contributes six pair witnesses and the four ordinary sites of $X_-$ contribute four more. The resulting thirteen exceed the capacity twelve. This proves disjointness.

### A forced partition

With both overlaps zero the slack in each pair count is three. An internal edge in a sign set costs at least six extra incidences, so $X$ induces a cubic bipartite graph. A member of $B_+$ has two more neighbours in $X_+$ than in $X_-$. At most one can have counts $(3,1)$ and the rest have $(2,0)$. Indeed replacing two by three uses two of the three spare incidences, and four would cost five. Interchanging signs gives the dual statement. The number of exceptions on either side is the same $`\epsilon\in\{0,1\}`$, by summing $Ab'=3t+2b'$ over $X_+$.

Each member of $X_+$ lies in exactly ten pair witnesses with its own side, of which six come from $X_-$ and at least three from $B_+$, since it sees at least three members of $B_+$. Thus no exterior site sees three members of $X_+$ unless it is the exceptional member of $B_+$. The same holds with signs reversed. All other sites outside $`X\cup B_+\cup B_-`$ have equal counts on the two sides. Exactly $`3-2\epsilon`$ have two on each side, by the remaining pair budget. In particular the set $H$ of sites outside $X$ with four contacts in $X$ has size three. There are 60 with two contacts, by the $`12\cdot11`$ outgoing incidences, and 24 sites $Q$ with none.

Writing $`D=1_Q-1_H`$, we have

```math
A1_X=2\mathbf1+1_X-2D,\qquad
AD=4\mathbf1-5\,1_X-2D .
```

The second equation follows by applying $A$ to the first. At sites of $X$ it gives exactly one neighbour in $H$, as there is none in $Q$. Hence the four-sets from the three sites of $H$ partition $X$. At $p$ the two signs of $X$ occur equally often among its neighbours since $t_p=b'_p=0$. Consequently $G$ contains zero, one or two sites of each sign of $X$, all among the $h$ sites missing $W$.

Likewise the two signs occur equally often on each colour class of $S$, by evaluating $At$ at the corresponding member of $C$. There is at most one of each sign in all of $S$. Indeed two members of $`X_+\cap S`$ would each see two members of $Z_+$ and hence share at least one. They would also each see three members of $X_-$ among at most four available outside the independent set $S$. This gives at least two further common neighbours. The same bound holds on $U$.

## The support cannot avoid the wings

**Claim.** Still assuming $n=e=0$, some colour class of $S$ or $U$ contains one site from each of $X_+,X_-$. Thus $`\lvert F\cap X\rvert`$ is two or four.

Suppose instead $`X\cap F=\varnothing`$. Write $P$ for the twelve sites with $c=r=1$, and $O$ for the 36 members of $Y$ missing $W$. Then $`X\subset O`$. We use parameters

* $`3\le h\le6`$, with the upper bound from $n=0$,
* $`\epsilon`$ as above,
* $`d_0=\lvert H\cap Z_+\rvert`$,
* $`j=\lvert G\cap X_+\rvert=\lvert G\cap X_-\rvert\le\min(2,\lfloor h/2\rfloor)`$.

For a vertex write $`\alpha,\beta`$ for its contact counts with $Z_+, Z_-$. On $O$ their difference is $t$. Each count is at most two by the walk budgets. The total number of contacts of $X_+$ with $Z_+$ is $`6+d_0`$ from the side of $Z_+$. From the other side it is six plus the contacts of $X_+$ with $Z_-$, hence $`6+\lvert H\cap Z_-\rvert`$. Thus the two triples have the same number $`d_0\le\epsilon`$ of exceptional sites.

On $S$ we have $`\alpha=1`$, and on single contacts with $R$ likewise. In both cases $`\beta=0`$. The sign-reversed identities also hold. A pair in $Z_+$ has one common neighbour in $C$ and the other in $O$. Therefore three sites of $O$ have $`\alpha=2`$, of which $d_0$ lie in $X_+$. Call the $`3-d_0`$ remaining sites **joint**. They have $`\alpha=\beta=2`$. Any two joint sites share at least one neighbour of each triple and cannot be adjacent. Cross pairs between the two triples require eighteen common-neighbour incidences, all in $O$. The joint sites give $`4(3-d_0)`$, and the sites of $X$ give $`4d_0`$. This leaves six sites with $`\alpha=\beta=1`$, so $`15+d_0`$ have both zero.

### Where the four-contact sites can lie

In this case $a,b$ and the cycle $W$ lie in $Q$. Denote the cardinalities of $Q,H$ inside a set $L$ by $Q_L,H_L$. At $a,b$ the equation for $AD$ gives $`Q_F-H_F=2j`$ in total, since $`D_p=1-j`$. Summing at the six cycle sites gives

```math
0=Q_F-H_F+2(Q_P-H_P)-2\epsilon-2d_0 .
```

Indeed neighbours on the cycle itself already supply the required sum. The exceptional sites in $`B_+\cup B_-`$ give $`2\epsilon`$ contacts, with an extra contact for each of the $`2d_0`$ exceptional doubles, and no site there belongs to $Q$.

No member of $O$ belongs to $H$. Otherwise $`H_F+H_P\le2-2\epsilon-1_{j=2}`$, leaving room for the proposed site, the exceptions and $p$ if necessary. Hence

```math
Q_F+Q_P+1_{p\in Q}
=H_F+H_P+j+\epsilon+d_0+1_{j=0}
\le3.
```

Such a site of $O$ has $`\alpha=\beta`$. If it sees $m$ sites in $P$, its contact counts with each kind of single are $`4+g-2\alpha-m`$. Subtracting its other neighbours from fourteen leaves $`2-g+2\alpha+m\le6`$ in $O$. Four of these are in $X$. Thus at most two members of $Q$ are available there and at most three elsewhere. But $AD$ requires at least six neighbours in $Q$ at a site of $H$.

### Exact finite check

The [replay](check_cubic.py) uses the [integer multipliers](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-rooted/extension/cubic-cases.txt). Run `python3 -I check_cubic.py` here with assertions enabled. The proof uses a list of possible row types and an inequality on vertices and edges. It allows every incidence matrix respecting the proved restrictions.

For each vertex let $v$ list membership indicators in this order.

1. The twelve classes $`\{a,b\},\{p\},C,R,S,U,Z_+,Z_-`$, single contacts with $R$, single contacts with $C$, $P,O$.
2. The three additional sets $`G,X_+,X_-`$.

In the code these columns are `ApCRSUZWrcPOG+-`. Let $l$ be the corresponding vector of set sizes and $w'$ the neighbour sums of $v$. For a row type $i$ the local vector $r_i$ and its required neighbour sum $s_i$ are

```math
r_i=(v,w',D), \qquad s_i=(w',12v+2l-w',4-5\,1_X-2D).
```

These follow from $`A^2+A=12I+2J`$ and the equation for $AD$.

The first thirteen coordinates of $w'$ are generated in `base`. At $p$, the third fibre has $h$ members in each of $O,P$ and $6-h$ single contacts of each kind. On $C$, each vertex sees two doubles on its own side and four members of $P$ by the opposite pair counts. Two singles remain. At a member of $S$, the remaining walk budgets through $Y$ into $C,R$ are five and two, with two of the first five used by the one neighbour in $Z_+$. Thus there are $3-m$ single contacts with $C$ and $2-m$ with $R$ if it sees $m$ sites of $P$. Use the dual rules on $R,U$. On $Y$ use the two walk budgets, with $m$ common to both, and $`2-g+c-r,2-g-c+r`$ neighbours in $S,U$. There are $2-g$ contacts with $G$. This leaves $O$ by subtraction.

For the final two coordinates, `types` uses the cubic degrees on $X$, the exception counts on $`B_+\cup B_-`$, and equal counts on the rest. On $X_+$ the numbers of neighbours in $B_+,B_-$ are $`3+k,k`$ with $`0\le k\le\epsilon`$. The $k$ opposite contacts include at most $d_0$ doubles and at most $`\epsilon-d_0`$ singles. The same restrictions apply with signs reversed.

The code discards membership in empty sets and adjacency within sets of size one. These sizes use the class counts above, including those of joint sites, each exception, and the intersections with $G$. A pair of adjacent types must fit in each other's neighbour sums. If their contact counts in a set of size $l_i$ add to more than $l_i$, the excess is a lower bound on common neighbours there. Sum these bounds within any family of disjoint sets and reject a sum greater than one. The test uses the twelve classes, the two sign supports and $G$ separately.

Next, for each row, assign a class to fourteen slots by the first twelve coordinates of $w'$. For each slot allow all still possible adjacent types in that class, with unlimited repetitions. Require the sums for membership in $`G,X_+,X_-`$ and for the five neighbour counts into $`Z_+,Z_-,P,X_+,X_-`$. The dynamic program starts from the required eight sums, subtracts one choice per slot, and retains the union of possible type bits at each remainder. A remainder outside the coordinate bounds from the remaining slots is discarded. At zero after all slots the union contains every type that could occur. Delete any unsupported edge in both directions and repeat until stable. This cannot delete a genuine edge, by induction using its fourteen actual neighbours. A type with no possible edges is discarded.

Finally let $c_i$ list the following quantities by row, with global totals $L$.

* The fifteen membership indicators, with totals $l$.
* Membership in $`G\cap O,G\cap P,H,Q`$, with totals $h,h,3,24$.
* Membership in $H$ within the four classes of doubles and singles in their listed order, with totals $`d_0,d_0,\epsilon-d_0,\epsilon-d_0`$.
* For each sign in order, membership in $G$ on that sign support of $X$, and the number of opposite $B$ contacts on that support, zero elsewhere. The totals for each sign are $`j,\epsilon`$.
* Membership in the joint sites, with total $`3-d_0`$.

Each record begins with $`h,\epsilon,d_0,j`$. The `all` line gives a vector of weights $u$ on these global counts. The other lines give weights $y_i$ on the local equations. Their keys give class letter, optional `g` for $G$, three digits for $`\alpha,\beta,m`$, a hyphen and the two contact counts with $X_+,X_-$. An absent weight vector is zero. In a graph of the prescribed types we must have

```math
u\cdot L
=\sum_{\text{vertices of type }i}(u\cdot c_i-y_i\cdot s_i)
+\sum_{\text{edges of types }i,k}(y_i\cdot r_k+y_k\cdot r_i).
```

The local terms cancel because neighbour sums are exact. There are 99 vertices and 693 unordered edges. Take the minimum vertex term over surviving types and the minimum edge term over surviving pairs, allowing the same type twice. In each nonempty case the resulting lower bound strictly exceeds $`u\cdot L`$.

There are 33 parameter cases. Twelve leave no type. The other 21 have integer certificates, with smallest positive difference 87,907. The search used linear programming and rounding. The displayed inequality with integer weights is what the checker verifies.

### Which of the 52 path types survive this test?

Return to a graph under $n=e=0$, now allowing $X$ in the wings. On the $C$ side, every [path](../SHORT.md#three-forced-paths-and-a-limit-of-the-incidence-test) uses four sites of $S$. A point of $Z_+$ misses $p$ because it is outside $G$, and misses $R$ since it is not a triple. The number of shared path sites, counted over the three unordered pairs of paths, is exactly $`\lvert S\cap X_+\rvert`$. Indeed the membership count of an $S$ site in the paths is $1+t$ there. No site is used three times. Apply the same observation on the $R$ side with $U,X_-$.

Use one-based lines of [the orbit file](../incidence.txt), after the [original orbit check](../check_short.py). Among the first sixteen mask bits, bit zero represents $p$ and bits thirteen through fifteen represent $R$. Keeping path masks all disjoint from `0xe001` and summing the population counts of the three pairwise bitwise intersections gives the following complete table.

| Number of shared sites | Orbit lines |
| --- | --- |
| 0 | 30 |
| 1 | 19 |
| 2 | 2, 3, 16, 17, 18 |
| 3 | 1, 14, 15 |

Thus, up to switching sides, the pair of orbit lines must be **19 with 19, or 19 with 30**. This is a restriction on the three path masks in each marking and is independent of all 75 appended columns in a file record. It makes no assertion about these orbits when there is a triple or an edge between doubles.

There is an additional restriction on the two signed sites of a nonempty wing colour class in $X$. They lie in the same fibre. For example each $Z_+$ site sees two members of the fibre at $a$, both in $S$. This gives six incidences on six sites of $S$ in that fibre, so $t$ sums to zero there. The pair must stay together since it is the only signed pair on $S$. Hence its two sites already share their fibre root and their cycle colour, leaving no other common neighbour. The same applies on $U$.

## Scope

By the [87-row extension result](https://github.com/1337isnot1337/solved-conjectures/blob/d08512814cabf2e63938d606400a8744286486e7/research/conway-99-rooted/fiber-matchings/BRIDGE.md), the [marked completion test](ROWS.md#what-to-impose-on-the-rows) can use 87 in place of 89 compatible full rows. The new equations and, when applicable, the forced wing contacts are necessary in any resulting graph. They do not supply those rows. The case $n=e=0$ with contacts in the wings remains open, as do other double-contact patterns and the $196/9$ minimum. These are author checks only. See the [source comparison](SOURCES.md#the-cubic-support). No independent mathematical review or Lean verification is claimed.
