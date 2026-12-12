# A single two-point transversal for large ground sets

As in [the two-pair theorem](PAIRS.md), let $`\mathcal F`$ consist of distinct subsets of $`[N]`$ with the intersection of every two distinct members a nonempty arithmetic progression (AP). Singletons and pairs count as APs. Use

```math
n=N-1,\quad P(u)=\binom u2,\quad z=\lfloor n/4\rfloor,\quad B=P(n+1)+1+z .
```

**Theorem.** For $`N\ge52`$, if a pair meets every member of $`\mathcal F`$, then $`\lvert\mathcal F\rvert\le B`$.

[Szabó's construction](https://arxiv.org/pdf/2607.23004#page=3) attains this. The pair can be anywhere and need not be a member. The [small-ground extension](SMALL.md) completes this argument, so at every ground size a counterexample needs at least three points to hit the family.

This is a partial result on [Erdős problem 272](https://www.erdosproblems.com/272), with a proof for this case across the range $`N\ge52`$. For comparison, [Wu](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf) reports a proof for $`N\ge4000`$ with no restriction on the transversal number. We use ideas from that work including the common AP core, isolated contacts, intrinsic pairs, counting by the actual step and separating the configurations with an AP on one side. We do not assume the reported threshold or the correctness of the large certificate archives. The two-root argument here uses bounds on the number of intrinsic pairs tailored to the actual minimum sizes at the two roots.

## 1. Assigning the two points

Suppose the assertion fails. We can add the transversal as a pair if necessary, since its intersection with every other member has size one or two. There is no common point by [Yang's theorem](https://arxiv.org/pdf/2607.23004#page=2), hence no singleton. By [the two-pair theorem](PAIRS.md) no other pair meets the family. Indeed any such pair must meet the pair we added.

Call a member *crooked* if it is not an AP. Denote the two points by $`p,q`$, with at least as many crooked members through $`p`$ as through $`q`$. Let

* $`X,Y`$ count crooked members and APs of size at least three, respectively, through $`p`$,
* $`c,I`$ count crooked members and APs of size at least three, respectively, avoiding $`p`$.

The latter members all contain $`q`$. Write $`a\ge3`$ for the minimum size among **all** members avoiding $`p`$. There is at least one such member. We have

```math
X\ge c,\qquad X+c+Y+I\ge B. \tag{1}
```

The pair itself accounts for the unit between $`B`$ and the size of a counterexample.

If all crooked members in a subfamily contain a fixed point and meet a set of $`j`$ other points, on a ground of size $`v+1`$, their number is at most

```math
K(v,j)=vj-P(j+1)=P(v)-P(v-j).
```

Indeed order the $`j`$ points and group by the first one hit. In group $`i`$ the two fixed points form an AP and the $`i-1`$ earlier points are unavailable, so the [core lemma](CORE.md) gives at most $`v-i`$ members. Thus

```math
X\le K(n,a),\qquad (a-1)c\le(n-1)(n-2). \tag{2}
```

The second count sums incidences away from $`q`$ among the $`c`$ crooked members, using the same lemma on the $`n`$-point ground excluding $`p`$.

If $`c\le K(n-1,2)`$ put $`k=2`$. Otherwise take the least $`k`$ with $`c\le K(n-1,k)`$, capping it at 18. Then every member containing $`p`$ but missing $`q`$ has size at least $`k+1`$. Indeed if such a member has $`j`$ points besides $`p`$, the $`c`$ members through $`q`$ must meet these $`j`$ points, giving $`c\le K(n-1,j)`$. We will also use that the number of crooked members through both points is at most $`n-1`$.

In fact $`c\le K(n-1,a-1)`$ and $`k\le a-1`$. The choice of orientation gives $`c`$ at most the number of crooked members containing $`p`$ but missing $`q`$, since members containing both cancel. Use the contact bound on these members on the ground without $`q`$, against the remaining $`a-1`$ points of a minimum avoider.

All AP members of a given step lie in a single chain and have a common point there, by pairwise intersection. The total of size at least three is therefore at most

```math
R(n)=\sum_{2d\le n}\left(\left\lfloor\frac{(\lfloor n/d\rfloor+2)^2}{4}\right\rfloor-3\right)
```

by the [AP inventory](ANCHOR.md#1-ingredients-and-outline). For each $`2\le j\le\min(k,a-1)`$ all the APs of sizes 3 through $`j`$ contain both $`p,q`$. They number at most $`S(j)=(j-1)j(j+1)/6`$ by specifying the two positions of $`p,q`$ in each length. Thus we can remove the inventory contributions $`\min(b,\lfloor n/d\rfloor+2-b)`$ of each length $`3\le b\le j`$ at each eligible step and add just $`S(j)`$ overall. This also works for any selected set of steps. We will use it both for all steps and for just the steps other than one.

## 2. The intrinsic pairs of a large crooked member

Translate a fixed root to zero. The ground is an integer interval of span $`n`$, possibly with points deleted. Each pair of distinct nonzero points $`x,y`$ in a member through zero is *intrinsic* if the AP hull of $`0,x,y`$ is missing some point from the member, that is, if the hull is not a subset. Its step is $`\gcd(\lvert x\rvert,\lvert y\rvert)`$. Such a pair is private among members through the root. Call a nonzero point in the member *isolated* if it belongs to no intrinsic pair.

If the member is crooked, its graph of intrinsic pairs has exactly one component with edges. Indeed choose a point of least nonzero absolute value $`d`$. Every point outside the maximal consecutive block on the $`d`$-grid through zero forms an intrinsic pair with the chosen point, by minimality of $`d`$ and the definition of the block. Points of the block have all their mutual hulls present. There must be at least one point outside the block. In particular if the member has size $`b`$ and $`f`$ isolated points, it has at least $`b-2-f`$ intrinsic pairs.

### An aggregate estimate

The following is a version of the isolated-point estimate used in [Wu, §4](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=12). We give the argument because the cost here is counted for each actual span. In a rooted collection of crooked members there are at most

```math
J_n=\sum_{d=2}^n
\left(2(\tau(d)-1)+\mathbf1_{\text{at least two distinct primes divide } d}\right)
\left\lfloor\frac nd\right\rfloor
```

isolated incidences. Here $`\tau`$ counts positive divisors.

Fix the isolated coordinate $`x`$ and reflect so $`x=g>0`$. On $`[0,g]`$ the trace is a union of grids from zero to $`g`$ of steps $`g/d`$ with $`d\mid g`$, by taking hulls with $`x`$. Record all indices $`d`$ of such grids present, and let $`e`$ be their lcm. Every point of the member is a multiple of $`g/e`$, since its hull with $`x`$ produces one of these grids.

If the grid of index $`e`$ is missing, the label $`e`$ has at least two distinct prime factors. It is unique at $`x`$. Two traces with this label would share the grids for all the prime powers dividing it. Their intersection, being an AP, would contain the full grid of index $`e`$.

Otherwise the trace is the full grid of index $`e`$. There is a point $`y`$ beyond a gap in this grid on one side or the other, since the member is crooked. Put $`b=g/\gcd(g,\lvert y\rvert)`$. The grid of index $`b`$ extends to $`y`$ by isolation, so $`b`$ is a proper divisor of $`e`$. At fixed $`x`$ the data $`(e,b,\text{side})`$ determine at most one member. For two such members the nearer exterior point belongs to both by extension of the grid of index $`b`$. Their intersection contains the full grid of index $`e`$ inside $`[0,g]`$ and must continue at least that grid to the nearer point, contradicting its gap.

This gives the displayed coefficient for each $`d=e\mid g`$. There are at most $`\lfloor n/d\rfloor`$ nonzero multiples over the two sides together.

### A bound for a specified minimum size

For an integer $`t\ge1`$ suppose a rooted collection of $`b`$ crooked members has minimum size at least $`t+2`$. The number of intrinsic pairs in these members is at least

```math
tb-D(n,t).
```

Here are the rules defining $`D`$ and their proof. The aim is to charge only a member with fewer than $`t`$ intrinsic pairs, and only for the deficit. Such a member has an isolated coordinate $`x`$ by the graph argument above. Choose one, using reflection as needed so $`x>0`$.

**Incomplete trace.** Suppose there is more than one divisibility-minimal step among the full grids on $`[0,x]`$. Take two such steps, writing them as $`dA,dB`$ with $`\gcd(A,B)=1`$ and $`2\le A\lt B`$. Then $`dAB\mid x`$. All pairs

```math
\{idA,dB\}\ (1\le i\lt B),\qquad \{dA,jdB\}\ (1\le j\lt A)
```

are intrinsic. For the first list the gcd is a proper divisor of $`dB`$. A present hull would supply that gcd as a point and isolation of $`x`$ would fill the corresponding grid to $`x`$, against minimality. The other list is symmetric. There are $`A+B-3`$ distinct pairs here. Charge the member at the private pair $`\{dA,dB\}`$. Its ratio specifies $`A,B`$ and the number of possible scales over both directions is at most $`\lfloor n/(AB)\rfloor`$. Include in $`D(n,t)`$ the sum over such coprime $`A,B`$ of

```math
\lfloor n/(AB)\rfloor\,(t+3-A-B)_+ .
```

We use $`v_+=\max(v,0)`$.

**Complete trace.** Now scale by the trace step $`d`$ so all coordinates are integers and $`x`$ is in the consecutive block about zero. Choose a side with points beyond a gap, reflecting the entire picture again if necessary so it is the positive side. Call the block $`[-L,R]`$ and take the first outside point $`y>R`$ on that side. Set $`g=y-R\ge2`$. Every block point $`i\ne0`$ with $`\gcd(i,y)\lt g`$ forms an intrinsic pair with $`y`$ since its hull requires a point strictly in the gap. In particular the absolute value of the isolated point is at least $`g`$, so $`L\ge g`$ if $`R\lt g`$.

There are also at least $`(t-L-R)_+`$ further intrinsic pairs, one from each remaining outside point to a block point of absolute value one. Consequently we may use the lower bound

```math
u(t,y,g)=\#\{i\in[-L_*,R]\setminus\{0\}:\gcd(i,y)\lt g\},\qquad
L_*=\max(t-R,\,g\mathbf1_{R\lt g}).
```

Indeed if $`L_* > L`$ each unit of extension costs at most one of the additional pairs.

When $`R>0`$ charge the member at the private pair $`\{1,y\}`$ in scaled coordinates. There are at most $`\lfloor n/y\rfloor`$ scales over the two directions together. Use the minimum of $`u(t,y,g)`$ over $`2\le g\lt y`$ capped at $`t`$, with default $`t`$, denoting the result by $`u_+(t,y)`$. Values $`g>t`$ can be skipped since the block contains $`1,\ldots,g-1`$ or their negatives. When $`R=0`$ charge at $`\{-1,y\}`$ instead, again with at most $`\lfloor n/y\rfloor`$ scales. Here $`u(t,y,y)=v-\lfloor v/y\rfloor`$ for $`v=\max(t,y)`$. Include in $`D(n,t)`$ the sum over $`2\le y\le n`$ of

```math
\lfloor n/y\rfloor
\left(t-u_+(t,y)+(t-u(t,y,y))_+\right).
```

This completes the estimate. For $`t=1`$ take $`D(n,1)=0`$. For $`t=2`$ also take the minimum with $`\lfloor n/2\rfloor+\lfloor n/4\rfloor`$ by the [single-pair classification](HOLES.md#long-nonprogressions).

### Application at the two points

Write $`L_p`$ for the number of distinct intrinsic pairs of the $`X`$ crooked members rooted at $`p`$, and $`L_q`$ for the corresponding number among the $`c`$ members through $`q`$ avoiding $`p`$. We have

```math
\begin{aligned}
L_p&\ge t X-D(n,t)-(t-1)(n-1) && (1\le t\le k-1),
\\ L_q&\ge t c-D(n,t) && (1\le t\le a-2),
\\ L_q&\ge (a-2)c-J_n .
\end{aligned} \tag{3}
```

For $`L_p`$ use at least one pair from each member shared by $`p,q`$, and the stronger bound for the rest. The estimate for $`L_q`$ applies on a ground with $`p`$ removed. We will always use $`L_p\le P(n)`$ and $`L_q\le P(n-1)`$.

## 3. Combining crooked members with progressions

### Weighted rectangles

Consider the AP members of length at least $`j+1`$ for $`j\ge2`$ through one root. At step $`d`$ in units of $`d`$ they are intervals $`[-i,h]`$ with $`i+h\ge j`$. Choose a weight $`0\le w\le1`$. Count each member as one unit and subtract $`w`$ for each *distinct* covered primitive pair of nonzero indices. Here primitive means gcd one, and we count even pairs forming an AP with zero. These pairs have physical gcd $`d`$ and none can be intrinsic at this root.

For given largest extents $`i,h`$ in the group, taken separately, the weighted value is at most

```math
\begin{aligned}
F(i,h)={}&(i-j+1)_++(h-j+1)_+-w(\Phi(i)+\Phi(h))
\\ &+\sum_{\substack{1\le x\le i,\ 1\le y\le h\\ x+y\ge j}}
     (1-w\mathbf1_{\gcd(x,y)=1}).
\end{aligned}
```

Here $`\Phi(i)`$ counts unordered coprime pairs of distinct positive integers up to $`i`$. The two extreme intervals cover all pairs on each axis. In the mixed part each absent eligible label pays for at most one uncovered pair and we may ignore other covered pairs. As in [the reduction to squares](HOLES.md#from-rectangles-to-squares), the mixed summand is symmetric and nonnegative. Thus $`2F(i,h)\le F(i,i)+F(h,h)`$.

Put $`G(v)=\max_{0\le i\le v}F(i,i)`$. The total weighted value over all steps is at most

```math
E(n,j,w)=\frac12\sum_{v=1}^n (G(v)-G(v-1))\left\lfloor\frac nv\right\rfloor .
```

For each increase at $`v`$ the eligible steps on an arm of length $`m`$ number at most $`\lfloor m/v\rfloor`$. Sum over the two arms. We obtain

```math
\begin{aligned}
Y&\le w(P(n)-L_p)+\min(E(n,2,w),E(n,k,w)+S(k)),
\\ I&\le w(P(n-1)-L_q)+E(n,\min(a-1,18),w).
\end{aligned} \tag{4}
```

The span in the second bound is still at most $`n`$, with just $`n-1`$ possible nonzero coordinates. The term $`S(k)`$ allows the shorter shared intervals.

### The triples through the first point

Let $`T`$ count unordered pairs of points other than $`p`$ which meet every member avoiding $`p`$. At most $`T`$ crooked members through $`p`$ are triples. Thus by the single-pair classification,

```math
L_p\ge 2X-T-b,\qquad b=\lfloor n/2\rfloor+\lfloor n/4\rfloor .
```

Together with $`L_p\ge X`$ this gives, for $`1/2\le w\le1`$,

```math
X-wL_p\le(1-w)\min(K(n,a),T+b). \tag{5}
```

Indeed the two linear bounds meet at $`X=T+b`$. Here are three estimates for $`T`$.

All the avoiders contain $`q`$ and have no further common point, by uniqueness of the pair. Two of them intersect in at most

```math
s=\min\left(n,\min_{2\le j\le5}
\max\left(2\,\mathrm{lcm}(1,\ldots,j),1+\left\lfloor\frac n{j+1}\right\rfloor\right)\right)
```

points. Otherwise at the minimizing $`j`$ each pairwise intersection has step dividing $`l=\mathrm{lcm}(1,\ldots,j)`$ and has more than $`2l`$ points, so contains $`q-l`$ or $`q+l`$. As in [the argument for missing triples](HOLES.md), one of those points is common. The bound $`s=n`$ is immediate. The avoiders include at least two members since they have size at least three. Hence $`2a\le n+s`$. For intersection size $`v\le s`$ a transversal pair hits that intersection or takes one point in each difference. This gives

```math
T\le K(n,v)+\left\lfloor\frac{(n-v)^2}4\right\rfloor
\le K(n,s)+\left\lfloor\frac{(n-s)^2}4\right\rfloor .
```

The last bound uses that $`P(u)-\lfloor u^2/4\rfloor`$ is nondecreasing for nonnegative integers $`u`$.

If $`k\ge3`$ then $`T=n-1`$. A pair missing $`q`$ would give $`c\le K(n-1,2)`$.

Suppose $`k=2`$ and $`c\ge n`$. Remove the $`n-1`$ pairs through $`q`$ from the graph counted by $`T`$. For each remaining vertex $`x`$ let $`t_x`$ be its degree and let $`d_x`$ count the crooked avoiders containing $`x`$, so $`d_x\le n-2`$. The $`c-d_x\ge2`$ crooked avoiders missing $`x`$ contain $`q`$ and every neighbor of $`x`$. When $`t_x>0`$ they contain the AP hull of all those points by the intersection condition. The core lemma in the ground excluding $`p,x`$ gives $`c-d_x\le n-2-t_x`$. Hence, putting $`D'=2n-4-c>0`$,

```math
t_x\le D'\frac{d_x}{n-2}\le D'.
```

For positive degree the first inequality uses $`d_x-(c-n+2)\le d_x(1-(c-n+2)/(n-2))`$. Every edge meets the $`a-1`$ points besides $`q`$ in a minimum avoider. Also $`\sum_x d_x\le P(n-1)+J_n+c`$ by the aggregate intrinsic-pair estimate. Summing degrees and using $`c\le2n`$ gives

```math
T\le n-1+D'\min\left(a-1,\left\lceil
\frac{P(n-1)+J_n+2n}{2(n-2)}
\right\rceil\right).
```

Let $`T_0=\min(K(n,a),K(n,s)+\lfloor(n-s)^2/4\rfloor+b)`$. For $`k=2`$ we sometimes maximize $`c+X-wL_p`$ for $`0\le c\le c_{\max}`$ using all these estimates. We use $`c+(1-w)T_0`$ for $`c\lt n`$ and also take the minimum with the last bound from (5) for $`c\ge n`$. This is piecewise linear. In addition to $`c_{\max}`$ and $`n-1`$ clipped to the domain, we check the integers either side of the intersection in the range starting at $`n`$, clipped to that range. The code may include an extra candidate outside this second range, which can only raise the upper bound.

## 4. When the progression avoiders cross the first point

In this and the next section consider just the family after removing the $`c`$ crooked avoiders. The [common point argument](ANCHOR.md) counts in precisely this situation, with one pair and $`I`$ AP avoiders. We use its counting inequalities before the final comparison with the target. All have been proved for the actual families regardless of how many members were removed.

First suppose $`I>0`$ and every AP avoider has points on both sides of $`p`$. Let $`D`$ be their largest step. Necessarily $`2\le D\le n/(a-1)`$. Translate $`p`$ to zero. Their residues are those of $`q`$, and these are nonzero modulo their steps. Form a list of distinct prime powers as in [the simultaneous reservation argument](ANCHOR.md#4-when-every-avoider-straddles-zero). More explicitly, for every prime $`b`$ for which some step is divisible by $`b^{1+v_b(q)}`$, list that power. Every step of an AP avoider is divisible by at least one listed power. Use the smallest power $`u`$ and, when there is one, the next smallest $`v`$.

Reserve all nonroot pairs whose points are both divisible by $`u`$ or both divisible by $`v`$. With just one power use only the first test. Then [the reservation argument](ANCHOR.md#reserving-pairs-at-several-moduli) assigns one unreserved intrinsic pair to every rooted crooked member. Also, no rooted AP step is divisible by either chosen power, so the primitive pairs for the rooted APs are unreserved. Writing $`V`$ for the number reserved, we can use

```math
V\ge P(\lfloor n/u\rfloor-1)+P(\lfloor n/v\rfloor-1)
-P(\lfloor n/(uv)\rfloor),
```

omitting the two terms involving $`v`$ in the single-power case. We may take the better of this and the one-power estimate. This counts nonzero multiples on the two sides, using that the chosen powers are coprime.

For each possible step $`d`$ the number of AP avoiders is at most

```math
\sum_{j=a}^{1+\lfloor n/d\rfloor}
 \min(j-1,2+\lfloor n/d\rfloor-j),
```

since the endpoints must be on opposite sides and lie in a fixed residue. Sum this over $`2\le d\le\lfloor n/(a-1)\rfloor`$ such that $`u\mid d`$ or $`d\ge v`$, calling the result $`I^*`$. In the single-power case take just multiples of $`u`$. From (4), using $`X`$ unreserved pairs in place of $`L_p`$,

```math
B\le c+I^*+w(P(n)-V)+(1-w)K(n,a)+
  \min(E(n,2,w),E(n,k,w)+S(k)). \tag{6}
```

One can always use the ordinary interval restriction of §6 below in this crossing case, since no ordinary interval avoids $`p`$. When $`I=0`$ use that restriction and (1)–(5) without any reservation.

## 5. An AP avoider lies on one side

Translate $`p`$ to zero again, reflecting if necessary so some AP avoider lies entirely on the positive side. Use the ground $`[-m,M]`$ with $`m+M=n`$. The symbols in this section have the meanings in [the one-sided argument](ANCHOR.md#5-an-avoider-lies-wholly-on-one-side). In particular, over AP avoiders put

```math
t=\max\min A,\quad u=\min\max A,\quad
w=t-1,\quad x=m+w,\quad h=M-u .
```

Thus $`1\le t\le u`$, $`x+h\le n-1`$ and $`\max(x,h)\le n-a`$ by the two witnesses. All rooted APs end at or beyond $`t`$ since they meet the witness starting at $`t`$. Let $`D`$ be the largest step of an AP avoider, so $`D\le\lfloor n/(a-1)\rfloor`$.

Write $`J(t),K_-(m,w),G,G_\infty,\eta_d,X_d`$ as in [§§5–7 of the common point proof](ANCHOR.md#6-counting-the-middle-exactly). In particular $`J(t)`$ is a count of pairs of steps, unrelated to the isolated-incidence bound $`J_n`$. Define

```math
\begin{aligned}
V(x,w)&=J(t)+K_-(m,w)-m+
\sum_{d=1}^m G_\infty(\lfloor m/d\rfloor,\lfloor w/d\rfloor),
\\ T_D&=\sum_{2\le d\le D}(1+\lfloor(x+1)/d\rfloor)(1+\lfloor h/d\rfloor)
+\sum_{D\lt d\le x}\lfloor x/d\rfloor\lceil h/d\rceil,
\\ U_D&=V(x,w)+x+h-P(x)-P(h)+(h-1)_++T_D.
\end{aligned}
```

The family with the $`c`$ crooked avoiders removed has one pair and size at least $`B+1-c`$. Applying [inequality (7) there](ANCHOR.md#7-bounding-the-infinite-range) with middle length $`n-x-h`$ gives

```math
n+z-c\le U_D. \tag{7}
```

Also

```math
I\le t(h+1)+\sum_{2\le d\le D}
(1+\lfloor(x+1)/d\rfloor)(1+\lfloor h/d\rfloor). \tag{8}
```

Indeed the ordinary intervals missing zero must start between 1 and $`t`$, since they meet the positive witness. Other avoiders have starts between $`-m`$ and $`t`$ in one residue at each step. All ends are between $`u`$ and $`M`$.

### A uniform bound on the two counts

For every $`D\le14`$,

```math
10 U_D+I\le 2214. \tag{9}
```

For $`0\le x,h\le1300`$ this is checked directly with (8). Here is the proof outside the square.

Let $`x>0`$ and $`L=\log x`$. From [the estimates in §7 of the common point argument](ANCHOR.md), the sum of $`G_\infty`$ in $`V(x,w)`$ is at most

```math
\begin{cases}
.214m^2+x(1+L)&x\le5000,
\\ .232m^2+x(1+L)+x(4+4L)(1+\log(x/5000)) &x>5000.
\end{cases}
```

Indeed for $`d>x/5000`$ both arguments are at most 5000. Use the first bound of (8) in that proof for those steps, and the second for $`d\le x/5000`$. The latter steps add at most $`4+4L`$ times the sum of $`m/d`$ over that range to the linear error. The coefficients of $`m^2`$ use $`\zeta(2)\lt1.645`$.

As in the same proof,

```math
T_D\le .645(x+1)h+(x+1)\log(x+1)+h\log14+13,\qquad
J(t)+K_-(m,w)\le x(1+L).
```

We have $`(x+1)\log(x+1)\le x(L+1.5)`$. Use (8), bound its nonordinary part by $`T_D`$, and write $`w=x-m`$. This gives

```math
U_D+.1I\le
-.5x^2-.5h^2+\alpha m^2+(.8095x-.1m)h
+x(5.25+3.1L)+6.3h+15+R ,
```

where $`(\alpha,R)=(.214,0)`$ up to 5000 and $`(.232,x(4+4L)(1+\log(x/5000)))`$ thereafter. The right side is convex in $`m\in[0,x]`$. At each endpoint, completing the square in $`h`$ gives at most

```math
-\delta x^2+x(10.4+3.1L)+35+R
```

for $`\delta=.034`$ up to 5000 and $`.016`$ thereafter. This is negative for $`x\ge1000`$ by evaluating the two bounds at 1000 and 5000 respectively and dividing by $`x^2`$. For the second bound the positive coefficient of $`x`$ is a quadratic $`f(L)`$ with $`f(L)>f'(L)>f''(L)`$ at $`L=\log5000`$, so $`f(L)/x`$ decreases from there.

For $`0\lt x\le1000`$ and $`h\ge1300`$ the upper bound before completing the square is decreasing in $`h`$ at both endpoints in $`m`$. With $`h=1300`$ both expressions are increasing in $`x`$ through 1000 and negative there. For $`x=0`$ the same bound holds on setting all terms involving $`x`$ to zero, directly from the formulas. This proves (9).

## 6. Further restrictions in the finite range

The combined estimates are strongest if the same parameters work for all of them. We record the extra restrictions used by the check.

### Ordinary intervals through the first point

Use $`t=0`$ for the crossing and empty cases of §4. Otherwise $`t`$ has its meaning in §5. Consider the actual ordinary intervals through zero of length at least three. Suppose their union has span $`s`$. For $`t=0`$ the number of possible endpoint labels in this union is at most $`\lfloor(s+2)^2/4\rfloor-3`$. For $`t\ge1`$ the bound is

```math
A_t(s)=\left\lfloor\frac{(s+2-t)^2}{4}\right\rfloor-\mathbf1_{t=1}.
```

Indeed ends must be at least $`t`$, and the product of the numbers of starts and ends has fixed sum of factors $`s+2-t`$. Write $`A_0(s)`$ for the preceding bound at zero.

If there are $`O`$ actual such intervals then

```math
O\le A_t(s)-\max(0,L_p+P(s)-P(n)). \tag{10}
```

Of the $`P(s)`$ pairs in the union away from zero, all same-sign pairs are covered by one of the two extreme intervals. Any uncovered mixed pair has positive endpoint at least $`t`$ since the interval reaching farthest left extends to at least $`t`$. Each uncovered pair thus gives a distinct missing label. At most $`P(n)-L_p`$ pairs can be covered.

For $`X\in[X_0,X_1]`$ and one inequality $`L_p\ge jX-e_j`$ from (3), put $`f=P(n)-P(s)+e_j`$. Then (10) gives

```math
O+X\le A_t(s)+\min\left(X_1,
\begin{cases}
\lfloor f/j\rfloor & f\ge jX_0,
\\ f-(j-1)X_0 & f\lt jX_0 .
\end{cases}\right).
```

This maximizes $`X-(jX-f)_+`$ at integer arguments. Take the best bound over $`j`$ and then the largest over $`\max(t,2)\le s\le n`$, allowing also $`X_1`$ for no such interval. Together with $`c_{\max}`$ and the inventory of nonordinary APs from §1 this gives a necessary lower bound on the number of ordinary AP avoiders. In §4 this lower bound must be at most zero.

### AP counts on one side

Use the notation of §5. Write $`D_0=\lfloor n/(a-1)\rfloor`$. For $`1\le d\le D_0`$ let $`A_d^+`$ bound the number of AP avoiders at step $`d`$ in residue zero and $`B_d^+`$ bound that number for any fixed nonzero residue. The starts are at most $`t`$ and the ends at least $`u`$. For nonnegative $`i,j`$ put

```math
C(i,j,e)=\#\{0\le b\lt i,\ 0\le c'\lt j:b+c'\le e\}.
```

The code `corner` evaluates this by inclusion-exclusion on $`b\ge i`$ and $`c'\ge j`$, using $`P(e+2)`$ before the subtractions, interpreted as zero for $`e\lt0`$. We use

```math
\begin{aligned}
A_d^+&=C(\lfloor t/d\rfloor,\ \lfloor M/d\rfloor-\lfloor(u-1)/d\rfloor,\ \lfloor M/d\rfloor-a),
\\ B_d^+&=C(1+\lfloor(x+1)/d\rfloor,\ 1+\lfloor h/d\rfloor,\ 1+\lfloor n/d\rfloor-a).
\end{aligned}
```

These count the possible endpoints by their offsets in the chain from the first possible start and last possible end. The sum of the offsets is at most the length of the chain minus $`a`$. In residue zero an avoider must start at a positive multiple of $`d`$ and the chain starts at $`d`$. In particular $`A_1^+`$ bounds the ordinary avoiders. For the nonzero residues the second expression maximizes the three inputs separately and also dominates the first expression.

At each step from two to $`D_0`$ there are two options.

* The AP avoiders at this step are absent or aligned with zero. We use $`A_d^+`$ and allow rooted APs.
* An AP avoider has nonzero residue. We use $`B_d^+`$ and there are no rooted APs of this step, since the two residues would give disjoint members.

We use the maximum contribution of the two options separately at each step. For a count of $`I`$ alone use $`A_1^+`$ and the indicated avoider bounds. For a joint count of $`I+Y`$ add, when permitted, the rooted AP count

```math
R_d=(1+\lfloor m/d\rfloor)(\lfloor M/d\rfloor-\lfloor w/d\rfloor)
-\mathbf1_{w\lt d\le M},
```

by counting labels with end at least $`t`$. Include all rooted steps through $`\lfloor n/2\rfloor`$ unless prohibited. We also combine $`X_1+\sum R_d`$ with the separate upper bound on $`c+I`$ from (3)–(4). The latter maximizes each resulting linear expression in $`c`$ at an endpoint of its range.

There is a further consequence of an unaligned step $`d`$. We can reserve all pairs of nonzero multiples of $`d`$ in the sense of §4. Indeed the avoider is free of multiples of some prime power dividing $`d`$, so the one-power argument already reserves at least these pairs. Thus we have (6) with $`V=P(\lfloor m/d\rfloor+\lfloor M/d\rfloor)`$ and $`I^*`$ replaced by any upper bound for $`I`$. We test each possible *first* such step, using only aligned counts at smaller steps. We also test the all-aligned case with $`V=0`$.

Finally we apply the more precise [one-sided inequality (6) of the common point proof](ANCHOR.md#nonordinary-avoiders-and-the-final-inequality). It gives

```math
n+z-c\le J(t)+K_-(m,w)-m+x+h-P(x)-P(h)
+\sum_{d\ge1}X_d+\sum_{d=2}^{D_0}\max(A_d^+,B_d^+-X_d).
\tag{11}
```

Here $`X_d`$ is the additional cost from the rooted APs defined in that proof, computed by `extra`. The term $`X_d`$ is saved in the nonzero residue option. In this count ordinary avoiders have already been included in the bound on the right. No extra term for them is needed.

### A weighted count with an end restriction

For $`n\lt124`$ we use the following additional test. At step $`d`$ put $`l=\lfloor w/d\rfloor`$. For actual largest extents $`i,j`$ with $`j>l`$ the upper bound on the number of rooted APs of size at least three, minus a weight $`\lambda`$ times the number of covered primitive pairs, is

```math
(i+1)(j-l)-\mathbf1_{l=0}
-\lambda\big(\Phi(i)+\Phi(j)+C_0(i,j)\big),
```

where $`C_0`$ counts coprime points in the positive rectangle with side lengths $`i,j`$. This is the same argument as (10), now for just the primitive pairs, in normalized units. Uncovered mixed pairs have their positive endpoint past $`l`$. Maximize with zero over $`i\le\lfloor m/d\rfloor`$ and $`j\le\lfloor M/d\rfloor`$ to get $`F_d^*`$.

Count $`I+Y`$ as above but replacing $`R_d`$ with $`F_d^*`$. The resulting number bounds $`I+Y-\lambda(P(n)-L_p)`$. Thus we add $`\lambda P(n)`$ and the bound on $`c+X-\lambda L_p`$ from (5), comparing the sum with $`B`$.

### Enforcing a common second point

For the last test at $`n\lt124`$ use each possible integer $`q\in[t,u]`$. Now if $`d\mid q`$ only the aligned option is needed. Otherwise the unaligned residue is fixed. If the first and last points of this residue in the ground are $`f,g`$, its avoider bound is zero for $`f>t`$ or $`g\lt u`$, and otherwise is

```math
C(1+\lfloor(t-f)/d\rfloor,\ 1+\lfloor(g-u)/d\rfloor,\ 1+(g-f)/d-a).
```

In the aligned option at such a step there are no AP avoiders. Use this in the combined bounds, (11), the first unaligned step test and the weighted count.

In the unweighted bound using $`R_d`$ we have one more saving. Let $`b_0`$ be the number of crooked members through both $`0,q`$. By applying the first contact bound through zero on the ground omitting $`q`$, using a minimum avoider with $`q`$ removed, we have

```math
X\le K(n-1,a-1)+b_0=K(n,a)-(n-1)+b_0.
```

If the family contains no ordinary interval of size at least three through both points, we have lost $`R=(m+1)(M-q+1)-\mathbf1_{q=1}`$ ordinary slots. Otherwise write $`J`$ for the union of all such intervals. Every crooked member counted by $`b_0`$ has AP trace on $`J`$ of a step dividing $`q`$. Indeed each interval forces an AP trace and all these traces have the same restriction on $`[0,q]`$, determining their common step.

Choose from each such member a point beyond its maximal block of that step through zero, including the possibility of a point off that grid. Such a point exists and is outside $`J`$. Two members choosing the same point cannot have comparable steps under divisibility. Otherwise their intersection, an AP, has the coarser step on $`[0,q]`$ and must continue at that step to the chosen point. This contradicts the choice in the coarser member. Thus each point is used at most $`b_1=\max(1,\tau(q)-1)`$ times, since for $`q>1`$ the full set of divisors contains comparable elements.

For each point left of $`J`$ we lose $`M-q+1`$ possible intervals by their left endpoint. For each point to its right we lose $`m+1`$ by their right endpoint. Each loss was counted at most twice. This gives at least $`b_0\min(m+1,M-q+1)/(2b_1)`$ missing intervals. Combining with the saving $`n-1-b_0`$ in the crooked count and allowing both cases, we may subtract

```math
\min\left(n-1,\ R,\ \left\lfloor\frac{(n-1)\min(m+1,M-q+1)}{2b_1}\right\rfloor\right)
```

from the unweighted upper bound using $`X_1=K(n,a)`$.

## 7. The infinite range

Assume $`n\ge1300`$. We first establish

```math
X+c>.08n^2,\qquad a-1>n/15,\qquad c\lt15n.
```

Indeed, by summing the AP inventory, $`R(n)\le.41125n^2+n(1+\log n)\lt.42n^2`$, giving the first inequality by (1). In particular $`X>.04n^2`$, so (2) gives $`v=(a-1)/n>.039`$. If $`v\le1/15`$ then

```math
\frac{X+c}{n^2}\le v-\frac12 v^2+\frac1n+\frac1{vn}\lt.08 .
```

For the last inequality the bound increases in $`v`$ on this interval by differentiation, and it suffices to take $`n=1300`$. Thus $`v>1/15`$ and the last claim follows from (2). In particular every AP avoider step is at most 14.

### How many AP avoiders are needed?

Suppose first that $`c\le2n`$. By [the missing triples estimate](HOLES.md), $`X+Y\le P(n)-(7/40)(n-1)(n-4)/6+(7/2)n`$. Inserting this in (1),

```math
I>.029n^2-4.4n .
```

For $`c>2n`$ we have $`k\ge3`$, so $`L_p\ge2X-7n/4`$. We use the following form of the [long progression estimate](HOLES.md#long-progressions). At weight $`33/40`$ the number of rooted APs of size at least four is at most $`.825`$ times the number of primitive bad pairs covered in their own steps, plus $`3.5n`$. Indeed the constant in that proof also includes a nonnegative term for the long nonprogressions. There are at most $`n`$ rooted AP triples since they are of the forms $`\{0,d,2d\}`$ for signed $`d`$ or $`\{-d,0,d\}`$ for positive $`d`$. Hence

```math
Y\le .825(P(n)-L_p)+4.5n .
```

In this case $`X>.08n^2-15n`$. Using (1), $`I>.139n^2-30n`$ follows. Both lower bounds for $`I`$ are positive. If some AP avoider lies on one side, (7) and (9) give $`10(n+z-c)+I\le2214`$. In either range of $`c`$ the corresponding lower bound for $`I`$ contradicts this, already at 1300 and then by monotonicity.

### The crossing case

With the reservation in §4 the same long progression estimate gives $`Y\le .825(P(n)-V-X)+4.5n`$. By (1) and (2),

```math
I-.825V\ge .175P(n-a)-18.25n .
```

For $`D=2`$ we have only $`u=2`$, so $`I\le n^2/16+n/4`$ by choosing opposite endpoints in the residue chain and excluding the adjacent pair. Also $`V\ge n^2/8-5n/4`$. These give $`I-.825V\lt-.03n^2`$, impossible.

If $`3\le D\le14`$ then $`a\le n/3+1`$ and the lower bound is greater than $`.02 n^2`$. To check the opposite estimate use $`2\le u\lt v\le15`$ with $`v=15`$ representing the single-power case. For each step the endpoint bound is $`n^2/(4d^2)+n/(2d)`$ by the same count. Therefore

```math
\begin{aligned}
\frac{I-.825V}{n^2}
&\le\sum_{\substack{2\le d\le14\\u\mid d\ \text{or}\ d\ge v}}
\left(\frac1{4d^2}+\frac1{2600d}\right)
\\ &\quad-\frac{33}{40}\left(
f(u)+\mathbf1_{v\le14}\left(f(v)-\frac1{2u^2v^2}\right)\right),
\quad f(j)=\frac1{2j^2}-\frac5{2600j}.
\end{aligned}
```

The largest right side over the 91 choices is $`18632370283/1298593296000\lt .015`$ at $`(3,4)`$. The finite check below also verifies the strict bound by rounding outward. This proves the theorem in the infinite range.

## 8. Reproducing the finite inequalities

[The C++17 verifier](transversal.cpp) needs no external data. The check is over integer inequalities necessary for a counterexample. It does not generate set families.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic transversal.cpp -o transversal
./transversal
```

### Table of one-sided bounds

`grids` computes $`C_0`$, $`\Phi`$ and $`G_\infty`$. For arguments through 1300 we need only take suffix maxima of the functions in [the common point proof](ANCHOR.md#6-counting-the-middle-exactly) through 5500. Indeed for $`i,l\le1300`$ and $`v>5500`$,

```math
F_i(v)-F_i(l)\le1301(v-l)-.27v^2+v/2+l^2/2\lt0
```

by the same elementary totient estimate in §7 of that proof. For $`i=0`$ all the needed increases are zero.

`sides` computes $`V(x,w)`$ exactly. To count $`J(t)`$ it generates the larger step $`e`$ from the smaller step $`d`$ and the common first multiple $`g=d(1+\lfloor w/d\rfloor)`$, trying $`2\le g/e\lt g/d`$. A divisor $`e>d`$ of $`g`$ cannot give a smaller multiple in $`[t,g)`$ since $`g-e\lt g-d\lt t`$. For $`K_-`$ it inserts each contribution at the first $`m`$ for which it counts, then sums cumulatively.

`envelope` inserts the right side of (8) for $`I`$ into $`10U_D+I`$ for each $`D=1,\ldots,45`$. For fixed $`x,h`$ the only terms depending on $`w`$ are

```math
10V(x,w)+(w+1)(h+1).
```

It suffices to take the upper convex hull of the points $`(w,V(x,w))`$ in order of increasing $`w`$. The middle of three points is removed when its preceding slope is at most its following slope, since it is then no higher than the chord. Along this hull the maximizing index is nondecreasing as $`h`$ increases. In $`T_D`$ the second sum for $`D=1`$ is formed using that $`\lceil h/d\rceil`$ increases at $`h=1,1+d,\ldots`$. Increasing $`D`$ replaces one term at a time. The code keeps bounds with $`x`$ fixed and without fixing it. They cover all $`0\le x,h\le1300`$.

### Ranges and comparisons

The outer loop takes $`51\le n\lt1300`$, $`3\le a\le n`$ and $`2\le k\le\min(a-1,18)`$. The range of $`c`$ starts at zero for $`k=2`$ and at $`1+K(n-1,k-1)`$ otherwise. It ends at the minimum of the bounds from §1, including $`K(n-1,k)`$ when $`k\lt18`$. The inventory and (2) can discard a whole range of $`k`$ at once.

`Band::prepare` uses (1)–(5). Let $`M_0`$ be the lower bound for $`X+c`$ from (1) and the inventory using shorter shared APs. With $`c_{\min}\le c\le c_{\max}`$ we use

```math
X_0=\max\left(\lceil M_0/2\rceil,M_0-c_{\max},c_{\min}\right),
\qquad X_1=K(n,a).
```

For $`w=1,.95,.9,.875,.86,.85,.84,.83,.825`$ we bound $`X+Y`$ by (4). In addition to (5), for each $`2\le j\le k-1`$ use $`X-wL_p\le(1-wj)X_0+w e_j`$ with $`e_j=D(n,j)+(j-1)(n-1)`$ from (3). We deduce a lower bound on $`I`$ by (1), subtracting $`c_{\max}`$ or, for $`k=2`$, combining $`c`$ with (5) as described there.

For $`n\le125`$ there is also a direct use of [the missing triples count](HOLES.md#the-cost-of-a-missing-triple). If $`H(v)`$ is the running maximum with zero of

```math
v^2+2v-5-w(4\Phi(v)-2),\qquad v\ge2 ,
```

starting with $`H(0)=H(1)=0`$, use

```math
X+Y\le wP(n)+(1-w)T+(1-w)b+
  \frac12\sum_{v=2}^n(H(v)-H(v-1))\left\lfloor\frac nv\right\rfloor .
```

Indeed at least $`P(n)-T`$ triples are missing. The coefficient $`(1-w)b`$ covers the single-pair exceptions. As for (4) we sum the two arm counts before taking the floor bound. Maximize $`c+(1-w)T`$ by the same piecewise linear rule as in (5), now omitting $`b`$ from the bounds on $`T`$ and using $`T\le K(n,a)`$ since every pair counted meets a minimum avoider.

Conversely, a lower bound on $`I`$ in (4) bounds $`L_q`$ above, hence $`c`$ above by (3). The verifier alternates these improvements up to four times. It can stop after any round since all the current inequalities are necessary. Integer prices use units of $`1/1000`$. In the fee calculations the left side after scaling is integral, so a half-unit in an upper bound can be dropped. Intermediate products involving long sequences of multiples use 64-bit integers.

`cross` checks §4, including the empty case, using all possible $`u\lt v`$ up to $`D_0`$ with $`\gcd(u,v)=1`$ and allowing $`v=D_0+1`$ as a sentinel for a single power. It admits extra labels by omitting the prime-power requirement. For a given first label $`u`$ the upper bound on $`I`$ is nonincreasing in $`v`$ because increasing $`v`$ restricts one more step to multiples of $`u`$. At $`n\le300`$ the ordinary interval test of §6 is used as well.

For a one-sided configuration use (7)–(8) with $`D_0`$ in place of $`D`$, which increases both bounds weakly. Compare the upper bound on $`10U_{D_0}+I`$ with ten times the left side of (7) at $`c_{\max}`$ plus the lower bound on $`I`$. This suffices for all $`n>300`$ as checked in the code. For the others `Local::examine` takes all $`0\le x\le n-a`$, $`0\le h\le\min(n-x-1,n-a)`$ and $`0\le w\le x`$ subject to (7)–(8). For each $`x,h`$ the necessary value of $`I`$ in (8) gives a lower bound on $`w`$. A suffix maximum of $`V(x,w)`$ checks whether (7) can hold anywhere past that bound. The remaining choices are checked by §6. The weights in the count with an end restriction are $`.5,.6,.7,.75,.8,.825`$.

If either case remains possible the entire original range of $`c`$ is subdivided into intervals of at most three consecutive integers and all tests are applied again. A surviving range, a step limit above the table or a position check outside its stated domain aborts the program.

### Results

```text
Crossing tail: 91 profiles, upper numerator 57392984 over 4000000000
One-sided maximum at D=14: 2214
n=51..1299: 542403 initial and 64 refined ranges past the first bounds
Maximum step limit 33, 4 ranges subdivided, 0 crossing and 22146 positional referrals
No surviving range.
```

This completes the proof. The computation was repeated with GCC's undefined-behavior sanitizer and standard library assertions. Both runs gave the displayed output. These are checks by the author, without independent review or Lean verification. The unrestricted problem remains open in this work.
