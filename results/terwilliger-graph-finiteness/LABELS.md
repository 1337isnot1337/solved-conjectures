# The label comparison for six common neighbors

This proves the inequality used in [Section 5 of the argument for six](SIX.md#5-the-limiting-configuration). All terminating decimals are exact. The arithmetic is small enough to check by hand. A [rational-arithmetic check](check_six.py) is included.

## 1. Data and conclusion

Let

```math
5/12\le a\le1/2,\quad b=1-a,\quad s=8ab,\quad
\tau=3/8,\quad v=\sqrt{\tau-b^2},\quad g=\sqrt{5}/12.
```

Thus $`v\ge g`$. On a set of $`t`$ points, $`1\le t\le6`$, take subsets with masses $`p\ge0`$. Subsets of size $`r\ge2`$ have mass at most $`b`$ each and any two meet in at most one point. At a point there can also be a finite or countable list of singleton masses. Through each point, the masses have sum at most one and sum of squares at least $`\tau`$.

For a choice of $`w,d_t,\ell`$ as specified below, define

```math
\begin{aligned}
B_t&=(1+d_t/t)a(6-t)-(t-1)+w(t-1-s),\\ f_r(t,p)&=r-1-\frac{2\ell\sqrt{(t-r)(t-r+d_t)}-\ell^2}{r}.
\end{aligned}
```

At each point sum $`p f_r(t,p)`$ over the subsets through it, and let $`M_t`$ be the average of these sums over the $`t`$ points. The factor $`1/r`$ in the last term distributes that contribution equally over a subset. Our claim is

```math
B_t+M_t\le0,
```

with equality possible only for $`a=1/2`$, $`t=3`$ and the three pairs carrying mass $`1/2`$ each.

Two elementary observations will be used repeatedly.

* If the total mass on slots of capacity $`b`$ is $`u\le1`$, the largest possible sum of squares on them is $`J(u)=u^2`$ for $`u\le b`$, and $`J(u)=b^2+(u-b)^2`$ otherwise. This follows by filling the largest slot first. Thus total mass at least $`b+v`$ is needed to reach $`\tau`$. Notice that $`b+v`$ is increasing in $`a`$ here.
* For $`t\ge2`$ a subset of size $`t`$ excludes all other nonsingleton subsets. When $`t\ge3`$, if there is a subset of size $`t-1`$, all other nonsingletons are pairs to the remaining point. On five points there are at most two triples in the absence of larger subsets. Two triples must intersect in one point, and a third could take at most one point from each of them.

## 2. The range from 0.487 to one half

Take $`w=1.47`$, all $`d_t=0`$, and $`\ell=0.655`$ on singletons, one on subsets of size two through five, and zero on six points. Here we allow an additional nonnegative amount of singleton mass at each point that counts toward total mass and the score but contributes zero to the sum of squares. Put $`D_t=0.655(2(t-1)-0.655)`$. Singletons have coefficient $`-D_t`$. The other coefficients, in order from $`r=2`$ to $`r=t`$, are

```math
\begin{array}{c|rrrrr}
t&2&3&4&5&6\\ \hline
2&1.5\\ 3&0.5&7/3\\ 4&-0.5&5/3&3.25\\ 5&-1.5&1&2.75&4.2\\ 6&-2.5&1/3&2.25&3.8&5
\end{array}
```

For $`t\ge2`$ the singleton coefficient is always the smallest. If a point has just one nonsingleton, its remaining singleton mass is at least $`v`$. For $`t\ge4`$ write $`u_t=t-3.5`$, so the coefficient of a pair is $`-u_t`$. A point supporting only pairs and singletons has score at most $`-u_t(b+v)`$. The next argument allows singletons larger than $`b`$.

Let $`x`$ be the total pair mass. For $`x\ge b+v`$ the bound is immediate. Otherwise the singleton penalty is at least $`D_t\sqrt{\tau-J(x)}`$. The function $`u_t x+D_t\sqrt{\tau-J(x)}`$ is concave on each of $`[0,b]`$ and $`[b,b+v]`$. At $`0,b,b+v`$ it is at least $`u_t(b+v)`$, using $`D_t\ge2u_t`$ and $`b+v\le2\sqrt{\tau}`$. Also, a point on one subset of size at least three, with only pairs and singletons besides it, pays at least $`u_t v`$ on these other slots.

For each row below take the largest of the indicated upper bounds for $`M_t`$.

```math
\begin{array}{c|l}
t & \text{bounds}\\ \hline
1&0.655^2\\ 2&1.5b-D_2v\\ 3&(7/3)b-D_3v,\quad 1/2\\ 4&3.25b-D_4v,\quad [3(5b/3-u_4v)-u_4(b+v)]/4,\quad 0\\ 5&4.2b-D_5v,\quad [4(2.75b-u_5v)-u_5(b+v)]/5,\quad [4(b-u_5v)+1]/5\\ 6&5b-D_6v,\quad [5(3.8b-u_6v)-u_6(b+v)]/6,\\  & [3(2.25b-u_6v)+2.25b+(1-b)/3+2/3]/6,\quad 1/3
\end{array}
\qquad (A)
```

For $`t=2`$ the bound also covers the absence of pairs. For $`t=3`$ use the pair coefficient when there is no triple. For $`t=4,5,6`$ the first two expressions handle the presence of a subset of size $`t`$ or $`t-1`$. For five points with triples but no larger subset, at most one point lies on two triples and can score up to one. The remaining points score at most $`b-u_5 v`$, also valid if there is no triple through the point. For six points with a four-set and no larger subset, at most one triple is possible, using both points outside the four-set. Thus at most one point of the four-set can also lie on a triple. Its score is at most $`2.25b+(1-b)/3`$. The two outside points each score at most $`1/3`$. This gives the third expression at six. With no four-set or larger subset the largest coefficient is $`1/3`$.

Each expression plus $`B_t`$ is convex in $`a`$, since $`v`$ and $`s`$ are concave. Substitution of $`0.487`$ and $`1/2`$ gives upper bounds below $`-0.010`$ at both endpoints for all expressions except the $`1/2`$ in row three. That expression plus $`B_3`$ is negative at $`0.487`$ and zero at $`1/2`$. To attain the latter bound each point must have total pair mass one. This forces the three masses in the equality statement.


## 3. The range from 5/12 to 0.487

Take $`w=(5a+0.619)/s`$ and

```math
(d_1,\ldots,d_6)=(0,0,0,0.3,6.5,150).
```

For $`r=2,3,4,5,6`$ take $`\ell=0.902,0.66,0.36,0.2,0`$ respectively. On a singleton use the nonnegative $`\ell`$ determined by

```math
p\ell^2=
\begin{cases}
0.266(p/g)^3 & 0\le p\le g,\\ 0.266 & g\le p\le0.22,\\ 0.228 & 0.22\le p\le0.415,\\ 0.094 & 0.415\le p\le0.52,\\ 0.063 & p\ge0.52 .
\end{cases}
```

At zero take $`\ell=0`$. At shared endpoints either value may be used. The same convention applies to limiting values. This defines bounded weights even before passage to the limit.

### Label size one

We show that $`\sum p\ell^2\le0.617`$. The largest slot has mass at least $`5/12`$ by the argument for [inequality (4)](SIX.md#2-a-sequence-with-an-uncovered-edge). Put $`c=0.433`$. For all other slots we claim

```math
\sum \min(1,p/g)^3\le 2+c^3.
```

Suppose the contrary. Let $`V`$ be their total mass, so $`V\le7/12`$. Their mass after removing the largest $`i`$ among them exceeds $`(2-i+c)g`$ for $`i=0,1,2`$. Indeed, with only that much mass, filling slots to $`g`$ before starting new ones gives a sum at most $`2-i+c^3`$. These tail bounds say their decreasing list of masses is majorized by

```math
\big(V-(1+c)g,\ g,\ cg,\ 0,\ldots\big).
```

In particular their sum of squares is no greater than that of this list, by summing the prefix inequalities against the decreasing sums of corresponding entries. Including the original largest mass, the total sum of squares is at most

```math
(1-V)^2+(V-(1+c)g)^2+(1+c^2)g^2.
```

This decreases on $`[(2+c)g,7/12]`$. At the left endpoint it is less than $`0.375`$, a contradiction.

If the largest slot has cost $`0.063`$, the total cost is therefore at most $`0.063+0.266(2+c^3)`$. Otherwise the largest mass is at most $`0.52`$ and costs at most $`0.094`$. The second mass exceeds $`0.22`$, since $`0.52^2+2(0.22)^2+0.04^2\lt\tau`$ is an upper bound if the second is at most $`0.22`$. Thus this slot costs at most $`0.228`$, and the total is at most $`0.094+0.228+0.266(1+c^3)`$. Both bounds are below $`0.617`$.

### Penalties for label sizes two to six

Let $`A_t=\sqrt{(t-1)(t-1+d_t)}`$. A singleton costs

```math
G_t(p)=-p f_1(t,p)=p\ell(2A_t-\ell)\ge0.
```

If the singleton masses at a point have sum of squares $`y`$, their total cost is at least $`H_t\min(1,y/g^2)`$, where

```math
(H_2,H_3,H_4,H_5,H_6)=(0.179,0.624,1.075,2.282,10).
```

For $`t=4`$ use $`1.135`$ in place of $`1.075`$ if all singleton masses are less than $`0.52`$. To check the bounds, for $`p\le g`$ the quotient $`G_t(p)/p^2`$ decreases until $`g`$. For $`p\ge g`$ on each interval of constant $`p\ell^2=C`$ the function $`2A_t\sqrt{Cp}-C`$ is increasing. Substitution at the four left endpoints $`g,0.22,0.415,0.52`$ gives the claimed bounds. When $`t\ge3`$, $`G_t(p)/p^2`$ is nonincreasing throughout, including its jumps. Indeed $`\ell\le1.2<A_t`$, so lowering $`\ell`$ at a jump decreases the cost, and differentiation on a constant-$`C`$ interval gives the sign from $`2\ell-3A_t<0`$. In particular for these $`t`$ the total cost is at least $`G_t(\sqrt y)`$, taking the smaller value at a jump.

The following are upper bounds on the nonsingleton coefficients, obtained by direct substitution.

```math
\begin{array}{c|rrrrr}
t&2&3&4&5&6\\ \hline
2&1.407\\ 3&0.505&2.146\\ 4&-0.527&1.644&3.0324\\ 5&-3.408&0.332&2.54&4.008\\ 6&-20&-7&0&3.025&5
\end{array}
```

For $`t=4,5,6`$ put $`u_t=0.527,3.408,20`$ respectively. On a point with at most one subset of size at least three, the pairs and singletons cost at least $`u_t v`$. Indeed, they must supply sum of squares at least $`v^2`$. If the total pair mass is $`x<v`$, the cost is at least

```math
u_t x+H_t\min(1,(v^2-x^2)/g^2).
```

This is concave on $`[0,v]`$, and $`H_t\ge u_t v`$. On a point with only pairs and singletons, replacing $`v^2-x^2`$ by $`\tau-J(x)`$ gives the lower bound $`\min(H_t,u_t(b+v))`$ by the same endpoint argument on $`[0,b]`$ and $`[b,b+v]`$.

For five points we need a slightly sharper bound when there are only pairs and singletons at the point. Their total cost is at least $`2.475`$.

* If all singleton masses are below $`g`$, replace $`H_5`$ by $`2.619`$ in the last argument, using $`G_5(g)>2.619`$. Also $`3.408(b+v)>2.475`$.
* If some singleton has mass at least $`g`$ and $`x\ge0.06`$, the cost is at least $`2.282+3.408(0.06)`$.
* If $`x<0.06`$, then $`\sqrt y\ge\sqrt{\tau-0.06^2}>0.609`$. Hence $`G_5(\sqrt y)\ge 2\sqrt{42(0.063)(0.609)}-0.063>2.475`$.

### Bounds on the average

Take the largest expression in the appropriate row as in (A).

```math
\begin{array}{c|l}
t&\text{bounds}\\ \hline
1&0.617\\ 2&1.407b-0.179\\ 3&2.146b-0.624,\quad 0.505\\ 4&3.0324b-1.135,\quad 3.0324(0.48)-1.075,\\  &[3(1.644b-u_4v)-u_4(b+v)]/4,\quad0\\ 5&4.008b-2.282,\quad [4(2.54b-u_5v)-2.475]/5,\\  &[4(0.332b-u_5v)+0.332]/5\\ 6&5b-10,\quad 3.025b-20v,\quad 0
\end{array}
\qquad (B)
```

The cases are the same as in (A) with two changes. In row four with the full four-set, its mass is at most $`0.48`$ if a singleton through the point has mass at least $`0.52`$. Thus one of the first two bounds holds at each point. In row six, a five-set leaves only pairs and singletons besides it. Without a five-set or six-set all coefficients are nonpositive.

Each expression plus $`B_t`$ is convex in $`a`$, since $`-v`$ is convex and

```math
B_t=(1+d_t/t)a(6-t)-(t-1)-5a-0.619+(t-1)w,\qquad
8w=0.619/a+5.619/(1-a).
```

Substitution at $`5/12`$ and $`0.487`$ gives values at most $`-0.002`$ throughout the table. This completes the comparison.
