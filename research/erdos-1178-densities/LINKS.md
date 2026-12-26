# Two edges in a link at the four-uniform Brown–Erdős–Sós threshold

OpenAI Codex and Cinna Davis, 26 December 2026

Fix an integer $`k\ge4`$. Let $`b(4,k)`$ be the limit superior, as $`n\to\infty`$, of the maximum of $`m/n^2`$ over simple four-uniform hypergraphs on $`n`$ vertices with $`m`$ edges in which every $`k`$ distinct edges span at least $`2k+4`$ vertices. Different edges may contain the same pair.

**Theorem.** For each such $`k`$,

```math
 \boxed{\displaystyle b(4,k)<\frac{19(k-3)}{1600}}.
```

In particular $`b(4,4)<19/1600`$ and $`b(4,5)<19/800`$. The conjectured value is zero. This is a partial result on Erdős problem 1178, <https://www.erdosproblems.com/1178>.

The earlier weighted shadow estimate gives $`889(k-3)/74240`$ as a strict upper bound. We use its rooted counting and marked vertex estimates. The extra information comes from retaining **both triples** left after deleting the common vertex of two edges. The nine weights between the triples have a bounded sum. If one vertex of the second triple has large weight to the center, its two companions must have small weights to the center. We use their combined share of the nine weights to bound the contribution of the large entry.

## 1. The two sampling laws

We use Sections 2–4 of *The weighted shadow at the Brown–Erdős–Sós threshold*, hereafter [W].

<https://github.com/1337isnot1337/solved-conjectures/blob/af3bc841457ffbdb07cf9c0cca2fafdaff25f647/research/erdos-1178-densities/WEIGHTED.md>

Write $`M=k-3`$, $`B=M/4`$, $`K=k-1`$. The degree of vertex $`c`$ is $`D_c`$. Give each vertex a measurable atom of length $`1/n`$ in the unit interval. Let $`A_n`$ count edges through a pair of vertices, extended to their atom rectangle and set to zero on each diagonal block. By [W], $`0\le A_n\le K`$, $`D_c=O_k(n)`$ and $`m=O_k(n^2)`$.

Along any sequence with $`n\to\infty`$, pass to a subsequence and relabel the atoms as in [W, Section 3] so that $`A_n`$ tends in cut norm to $`W`$. Use a symmetric Borel version with values in $`[0,K]`$. Put

```math
 T=W/B,\qquad v(x)=\int_0^1 T(x,y)\,dy,\qquad q=\int_0^1 v(x)\,dx,
 \qquad p_n=\int A_n=\frac{12m}{n^2}\longrightarrow Bq.
```

All integrals without a specified measure use Lebesgue measure. The rows of $`A_n`$ have integrals $`3D_c/n`$, converging as functions in $`L^2`$ to $`Bv`$ by [W]. Thus

```math
 C_n=\sum_c D_c^2,\qquad \frac{C_n}{n^3}\longrightarrow \frac{B^2}{9}\int v^2.
 \tag{1}
```

Suppose $`q>0`$. Set $`\mu=4\int v^2/q\ge 4q`$. In particular $`C_n`$ has order $`n^3`$.

* In the **ordinary law**, choose a uniform edge, order its vertices uniformly and sample coordinates $`X=(X_1,X_2,X_3,X_4)`$ independently and uniformly in the corresponding atoms. Adjoin an independent uniform point $`Z`$ of the interval.
* In the **rooted law**, choose uniformly among the $`C_n`$ ordered pairs of edges with a specified common vertex $`c`$, allowing equal edges. Put the center first and order the other two triples independently and uniformly. Sample as above, using the same coordinate for the center and independent draws for all other positions, even for repeated atoms. Denote the two edges by $`X`$ and $`(X_1,Y_1,Y_2,Y_3)`$.

By compactness of the cubes take simultaneous weak limits, writing $`\mathbb E`$ for ordinary limiting expectation and $`\mathbb E_\nu`$ for rooted limiting expectation. Under the ordinary law $`Z`$ remains uniform and independent of $`X`$. Under the ordinary law each ordered pair of distinct positions in $`X`$ has finite density $`A_n/p_n`$ and limiting density $`T/q`$ by [W, Section 3]. In particular, under the ordinary law $`X_i`$ has limiting density $`v/q`$. Define

```math
 z_i=T(X_i,Z),\quad S=\sum_i z_i,\quad P=\sum_{i\ne j} z_i z_j,
 \qquad \mathbb E S=\frac4q\int v^2=\mu.
```

The sum in $`P`$ counts ordered pairs. In the rooted limit put

```math
 x_j=T(X_1,Y_j),\qquad y_j=\sum_{i=2}^4T(X_i,Y_j)\qquad (1\le j\le3).
```

**Lemma 1.** Almost surely under $`\nu`$,

```math
 x_j+x_\ell\le2\quad(j\ne\ell),\qquad \sum_{j=1}^3 y_j\le4.
 \tag{2}
```

For each $`j`$ and every bounded Borel function $`f`$ on the range of these arguments,

```math
 \mathbb E_\nu f(x_j,y_j)
 =\frac4\mu\mathbb E[z_1 f(z_1,S-z_1)]
 =\frac1\mu\mathbb E\sum_{i=1}^4 z_i f(z_i,S-z_i).
 \tag{3}
```

Here one can take the whole rectangle $`[0,K/B]\times[0,3K/B]`$ as the domain.

**Proof.** We will use the following approximation several times. If a pair of coordinates has densities bounded by a common constant throughout a weakly converging sequence, the limiting pair has the same bound, by testing continuous nonnegative functions. Hence in expectations against continuous bounded tests we can pass a fixed bounded Borel kernel on this pair to the limit. Approximate it in Lebesgue $`L^1`$ by bounded continuous functions. The same argument applies to Lipschitz functions of a fixed finite list of such evaluations, by summing the errors. This needs no density for a whole edge.

An ordered edge whose first vertex is $`c`$ has probability $`1/(24m)`$ in the ordinary law and $`D_c/(6C_n)`$ as either edge of the rooted pair. The ratio $`4mD_c/C_n`$ is uniformly bounded along the subsequence by (1). Thus each internal pair density is bounded in the rooted law too.

In [W, (7)] take the marked position to be the first one and the omitted position to be the remaining leaf after choosing $`j,\ell`$. In the notation of [W], the mark $`i`$ is the position of $`X_1`$ and the center index is the position of the third, unused leaf. Applied to the second edge, that estimate says that the expectation of $`(T(X_1,Y_j)+T(X_1,Y_\ell)-2)_+`$ tends to zero when this edge has the ordinary law. Here $`t_+=\max(t,0)`$. Bounded bias preserves this convergence under the finite rooted law. The approximation just given proves the first part of (2).

For the second part, take continuous tests $`a(X),b(X_1,Y_1,Y_2,Y_3)`$ with values in $`[0,1]`$. By [W, (4)], the sum of the nine $`A_n(X_i,Y_j)`$, $`2\le i\le4`$, $`1\le j\le3`$, is at most $`M`$ outside $`O_k(n^2)`$ rooted pairs. After multiplying by $`ab`$ the error in rooted expectation is $`O_k(n^2/C_n)=o(1)`$.

Condition at finite size on $`c`$ and its atom coordinate. The two triples are independent under this conditioning. Each leaf has conditional density at most $`nK/(3D_c)`$ for $`D_c>0`$, since the probability of a specified vertex $`s`$ in that position is $`A_n(c,s)/(3D_c)`$, writing the kernel at its vertex labels. Weighting a side by its test preserves the bound on its unnormalized marginal. Thus replacing $`A_n`$ by $`W`$ in each tested cross term costs at most

```math
 \sum_{c:D_c>0}\frac{D_c^2}{C_n}
       \left(\frac{nK}{3D_c}\right)^2\|A_n-W\|_\square
 \le\frac{n^3K^2}{9C_n}\|A_n-W\|_\square=o(1).
```

Indeed the cut norm bounds integrals against products of two $`[0,1]`$-valued functions by integration over level sets. The coefficient of the norm on the right also bounds the unconditional cross-pair densities. Pass the fixed $`W`$ to the limit by the approximation above and divide by $`B`$. We obtain

```math
 \mathbb E_\nu\left[ab\left(\sum_j y_j-4\right)\right]\le0.
```

Every nonnegative continuous function on the seven-coordinate cube is a uniform limit of nonnegative sums of such products. Use multilinear interpolation on finer grids, grouping the nonnegative one-coordinate hat functions by side and assigning the center factor to the first side. The displayed inequality therefore holds with every nonnegative continuous test. By regularity of the resulting signed measure this gives the second part of (2).

Finally, the finite law of $`(X,Y_j)`$ has density

```math
 \frac{4mn}{3C_n}A_n(X_1,Z)
```

relative to the ordinary law of $`(X,Z)`$. Multiply the bias of the first edge by the conditional density $`nA_n(X_1,Z)/(3D_c)`$ of the leaf. For a continuous product test $`a(X)b(Z)`$ in $`[0,1]`$, integrating $`a`$ conditionally on $`X_1`$ and multiplying by its marginal density gives a function bounded by $`K/p_n`$. Independence of $`Z`$ then allows the same cut norm replacement, with error at most $`(4mn/(3C_n))(K/p_n)\|A_n-W\|_\square=o(1)`$. The ordinary pair $`(X_1,Z)`$ has bounded density, so we may pass the fixed $`W`$ to the limit. By (1),

```math
 \frac{4mnB}{3C_n}\longrightarrow\frac q{\int v^2}=\frac4\mu .
```

Product tests identify measures. The limiting law of $`(X,Y_j)`$ thus has density $`4T(X_1,Z)/\mu`$ relative to the ordinary limiting law of $`(X,Z)`$. Evaluating the Borel test of the two indicated weights gives (3), using exchangeability for the last equality. This identifies one leaf jointly with the entire first edge. We have imposed no conditional independence on the limiting triples. $`\square`$

Two consequences will be useful. First, (3) gives $`x_j>0`$ almost surely. Thus (2) forces every $`x_j<2`$. Taking $`f(x,y)=\mathbf1_{\{x\ge2\}}`$ in (3) shows that every $`z_i<2`$ almost surely as well. Second, taking $`f(x,y)=y`$ gives the triangle estimate directly,

```math
 \frac{3}{\mu}\mathbb E P=\mathbb E_\nu\sum_j y_j\le4 .
 \tag{4}
```

**Why retain the three leaves together?** Consider the following numerical law for the outside vector, with each vector uniformly permuted. Take $`t=1-\sqrt5/3`$, $`h=2-t`$, and give

```math
 (1,1,t,0),\qquad (h,1,0,0)
```

relative masses $`n_0=2h/t`$ and $`1`$. Then $`3\mathbb E P-4\mathbb E S=(n_0(8t-2)-2t)/(n_0+1)=0`$ since $`9t^2-18t+4=0`$, and $`\mathbb E S=(39+2\sqrt5)/19>57/25`$. In the marginal obtained by weighting each entry by its value and dividing by $`\mathbb E S`$, the masses of $`t,h`$ have ratio $`2:1`$. This marginal can be coupled in triples satisfying the first part of (2) by mixing $`(1,1,1)`$ with a random permutation of $`(h,t,t)`$, giving the latter three times the marginal mass at $`h`$.

But (3) requires that $`x_j=h`$ have $`y_j=1`$, while $`x_j=t`$ has $`y_j=2`$. Whenever one $`x_j=h`$, the other two must equal $`t`$ by the marginal support and the first part of (2). This would give $`\sum_j y_j=5`$. Thus the combined constraint rules out this numerical law. It was only an example for the separate scalar conditions.

## 2. A test of the joint constraint

All terminating decimals below are exact rational numbers. On $`[0,1]`$ put

```math
 l(t)=\min\{.48t,\ .024+.2t,\ .08,\ .16(1-t)\},
 \qquad g(t)=\min\{.44t,\ .88(1-t)\}.
```

Both functions are concave, nonnegative and vanish at both endpoints. Their ratios to $`t`$ are nonincreasing, with values at zero defined by right limits. For $`0\le u\le1`$ put

```math
 H(u)=2(1+u)\frac{l(1-u)}{1-u},\qquad
 N(u)=(1+u)\frac{g(1-u)}{1-u}.
```

Use the bounded test

```math
 r(t,y)=
 \begin{cases}
 l(t)/t+(g(t)/t)(2-y)_+ & 0\le t\le1,
 \\ -(H(u)+N(u)y)/(1+u) & t=1+u,\quad 0\lt u\le1 .
 \end{cases}
```

Extend it by zero for $`t>2`$. Under (2) we have $`\sum_j r(x_j,y_j)\ge0`$. Indeed, if one entry, say $`x_1`$, is $`1+u>1`$, both other entries are at most $`1-u`$. Their two $`l`$ ratios therefore sum to at least $`H(u)/(1+u)`$. Their $`g`$ ratios are each at least $`N(u)/(1+u)`$, and

```math
 (2-y_2)_++(2-y_3)_+\ge4-y_2-y_3\ge y_1 .
```

If every entry is at most one, each test is nonnegative. By (3) we have proved

```math
 \mathcal L=\sum_{i=1}^4 z_i r(z_i,S-z_i),
 \qquad \mathbb E\mathcal L\ge0 .
 \tag{5}
```

**Lemma 2.** For any four real numbers $`0\le z_i\le2`$, define

```math
 D=4S-P-6,\qquad R=D+\mathcal L.
```

Then $`R\le .08`$. If $`1<\max_i z_i<2`$, the inequality is strict.

**Deduction of the theorem.** By (4), (5) and Lemma 2,

```math
 \frac83\mu-6\le\mathbb E D\le\mathbb E R\le .08,
 \qquad \mu\le57/25.
```

Equality for $`\mu`$ forces $`R=.08`$ almost surely. We already excluded entries at least two. Strictness in the lemma would then force all entries into $`[0,1]`$. There $`D\le0`$ by separate affinity, since on a binary vector with $`j`$ ones its value is $`-(j-2)(j-3)`$. This contradicts $`\mathbb E D\ge.08`$. Hence $`\mu<57/25`$.

Choose extremal systems along a sequence attaining the limit superior and take the above subsequence. If $`q=0`$ the limit is zero. Otherwise

```math
 b(4,k)=\frac{Mq}{48}\le\frac{M\mu}{192}<\frac{19M}{1600}.
```

This choice of sequence is what makes the conclusion strict for the limit superior. The same argument gives the degree estimate

```math
 \sum_c D_c^2\le \frac{19M}{100}mn+o_k(n^3).
```

Indeed along each extracted subsequence of positive limiting density, (1) gives $`C_n/(mn)\to B\mu/3<19M/100`$. At zero density $`C_n=o(n^3)`$ by (1). Thus no sequence has positive limiting excess on division by $`n^3`$.

## 3. Proof of Lemma 2

Call an entry **high** if it exceeds one and **low** otherwise. A low entry $`t`$ contributes $`l(t)+g(t)(2-y)_+`$ to $`\mathcal L`$, where $`y`$ is the sum of its companions. A high entry $`1+u`$ contributes $`-H(u)-N(u)y`$. Each contribution is nonincreasing in the companion sum.

Fix the high entries. With all other entries held fixed, the contribution of a low entry is affine in that entry between consecutive nodes

```math
 0,\quad a=3/35,\quad .28,\quad .5,\quad 2/3,\quad 1.
 \tag{6}
```

The other low contributions are convex in this entry, while $`D`$ and the high contributions are affine. Thus a maximum over the low coordinates is attained at nodes by moving one coordinate at a time to an endpoint. This also suffices for strictness at fixed high entries. Call an entry **large** if it is at least $`2/3`$. The **small** nodes are $`0,a,.28,.5`$.

For reference, substitution with $`\delta=1-u`$ gives

```math
 \begin{aligned}
 H(u)&=
 \begin{cases}
 .96(2-\delta) & 0\le\delta\le a,
 \\ .096/\delta+.752-.4\delta & a\le\delta\le.28,
 \\ .32/\delta-.16 & .28\le\delta\le.5,
 \\ .32u(1+u)/(1-u) & .5\le\delta\le1 ,
 \end{cases}
 \\ N(u)&=
 \begin{cases}
 .44(2-\delta)&0\le\delta\le2/3,
 \\ .88u(1+u)/(1-u)&2/3\le\delta\le1 .
 \end{cases}
 \end{aligned}
 \tag{7}
```

In particular $`H(u)\ge.32u`$ and $`N(u)\ge.88u`$. For the first inequality use $`H\ge.48`$ when $`\delta\le.5`$ by monotonicity of $`l(t)/t`$. For the second use $`1+u\ge2u`$ when $`\delta\le2/3`$.

### Three or four large entries

Keep any three large entries, of sum $`L`$. Compare a fourth entry $`t>0`$ with zero. The change in $`D`$ is $`(4-2L)t`$. If $`L\ge7/3`$, this is at most $`-2t/3`$. The new test adds at most $`.48t`$ because $`L\ge2`$, and the previous tests do not increase.

The only remaining node possibility is three copies of $`2/3`$. Here $`D`$ is unchanged and the old tests lose exactly $`.88\min(t,2/3)`$ in total. For $`0<t\le1`$ this exceeds $`.48t`$, which bounds the new contribution. For $`t>1`$ the new contribution is nonpositive and the loss is strictly positive. Thus setting the fourth entry to zero strictly increases $`R`$ whenever it was positive.

With the fourth entry zero, replacing any high $`1+u`$ by one also increases $`R`$ strictly. Its two large companions have sum $`L'\ge4/3`$, and the penalty removed satisfies

```math
 H(u)+N(u)L'\ge(.32+.88\cdot4/3)u>4u/3\ge(4-2L')u .
```

For three large lows write $`d_i=1-z_i\in\{0,1/3\}`$ for their deficits. Now $`D=-2\sum_{i<j}d_id_j`$ and each test is $`.16d_i+.88d_i\sum_{j\ne i}d_j`$, with indices restricted to the three entries. Thus

```math
 R=.16\sum_i d_i-.24\sum_{i\lt j} d_i d_j.
```

By the number of nonzero deficits the values are $`0,.16/3,.08,.08`$. This proves the lemma in this case.

### All entries low, at most two large

Write the two smallest entries as $`s\le t\le.5`$, the others as $`1-v,1-w`$, and put $`b=s+t`$. For small nodes,

```math
 C(s,t)=l(s)+l(t)-2st\le.08 .
 \tag{8}
```

For $`s=0`$ this is the cap on $`l`$. For $`s=t=a`$ we get $`.96a-2a^2<.068`$. For $`s=a,\ t\ge.28`$ use $`2t>.48`$, and for $`s,t\ge.28`$ use $`.16-2(.28)^2`$.

Expanding gives $`D=-2st-2(1-b)(v+w)-2vw`$. The two larger entries contribute at most $`(.16+.88(1-b))(v+w)+1.76vw`$, since the positive part at $`1-v`$ is $`1-b+w`$ and similarly for $`1-w`$. The two small $`g`$ terms contribute at most $`.44b(v+w)`$. Hence

```math
 R\le C(s,t)+(1.56b-.96)(v+w)-.24vw .
 \tag{9}
```

For $`b\le.6`$ this suffices. The only larger sums in (6) for two small nodes are $`.78`$ and $`1`$, both with $`v,w\le.5`$. At $`b=.78`$, $`C=-.12`$ and the bound is increasing in both variables, giving at most $`-.12+.2568-.06=.0768`$.

At $`b=1`$, $`C=-.34`$ and the small $`g`$ terms total exactly $`.44(v+w-.5)_+`$. Thus subtract $`.44\min(v+w,.5)`$ from (9). For $`v+w\le.5`$ the result is at most $`-.34+.16\cdot.5`$. Otherwise it increases in each variable and is at most $`-.34+.6-.22-.06`$.

### Two entries at least one, at least one high, at most two large

First observe that $`H(u)+N(u)>2u`$ for $`u\ge1/3`$. On $`0\le\delta\le a`$ the difference is $`.8+.6\delta`$. On $`[a,.28]`$, $`[.28,.5]`$ and $`[.5,2/3]`$ the respective differences from (7) are

```math
 .096/\delta+1.16\delta-.368,\qquad
 .32/\delta+1.56\delta-1.28,\qquad
 .64/\delta+1.88\delta-2.08 .
```

Each is positive by $`A/\delta+B\delta\ge2\sqrt{AB}`$.

Write the two entries as $`1+u,1+w`$, allowing one zero excess. The high formula also holds at excess zero. The remaining small nodes $`s,t`$ have sum $`b`$ and their $`g`$ terms vanish. Put

```math
 A_b(u)=2u-H(u)-N(u)-b(2u+N(u)).
```

Then

```math
 R=C(s,t)+A_b(u)+A_b(w)-2uw-wN(u)-uN(w).
 \tag{10}
```

We have $`A_b(u)<0`$ for $`u\ge1/3`$. For $`0\le u\le1/3`$, use $`H+N=1.2u(1+u)/(1-u)\ge1.2u+2.4u^2`$ and $`N\ge.88u`$ to get

```math
 A_b(u)\le(.8-2.88b)u-2.4u^2 .
```

Let $`c=(.8-2.88b)_+`$. When both excesses are at most $`1/3`$, the quadratic loss in (10) is at least

```math
 2.4(u^2+w^2)+3.76uw
 =2.14(u+w)^2+.26(u-w)^2 .
```

Thus $`R-C\le c^2/8.56`$ by maximizing the quadratic in $`u+w`$. If an excess exceeds $`1/3`$, discard its negative contribution and the cross terms. The other excess gives at most $`c^2/9.6`$. For $`b=0,a,2a`$ the respective bounds $`C+c^2/8.56`$ are below $`.075,.078,.079`$ by substitution of $`C=0,.48a,.96a-2a^2`$. Otherwise $`b\ge.28`$, so $`c=0`$ and any positive excess gives a strict decrease from (8).

### One high and no entry equal to one

It remains to consider a maximum with a single fixed high $`1+u`$, and at most one other large entry, which can only be $`2/3`$. Maximize over **all** three low coordinates in $`[0,1]`$ and take a node maximizer. If it falls in a previous case we are done.

Two positive small nodes $`s,t`$, except for $`s=t=a`$, would allow a strict increase by merging them into $`s+t,0`$. The merged value is in $`[0,1]`$, so it is an admissible competitor even off the nodes. The gain in $`D`$ is $`2st`$. The other two tests are unchanged. Write $`L`$ for the sum of the other two entries, which is at least one. The old positive parts are $`(2-L-t)_+,(2-L-s)_+`$, both at most the new $`(2-L)_+\le1`$.

* If $`s+t\le2/3`$, linearity of $`g`$ here prevents any loss in its terms. For $`(a,.28),(a,.5),(.28,.28)`$ the respective losses in $`l`$ are $`.48a,.64a,.0896`$, each below $`2st`$.
* For $`(.28,.5)`$ the $`l`$ loss is $`.1248`$. The $`g`$ loss is at most $`.44(.78)-.88(.22)=.1496`$, by bounding both original positive parts by the new one. Their sum $`.2744`$ is below $`.28`$.
* For $`(.5,.5)`$ each old positive part is at most $`.5`$. The total loss is at most $`.16+.44\cdot.5=.38<.5`$.

Thus the positive small entries are a single $`.28`$ or $`.5`$, or $`j`$ copies of $`a`$ for $`0\le j\le3`$. Denote their sum by $`b`$ and set

```math
 C_b=\sum_{i\ {\rm small}}l(z_i)
      -\sum_{\substack{i\ne j\\i,j\ {\rm small}}} z_i z_j .
```

For the singletons $`C_b=.08`$, and for $`j`$ copies of $`a`$ we have $`C_b=.48b-j(j-1)a^2`$. Even at $`j=3`$ this last value is below $`.0794`$. In particular $`b\le.5`$ and $`C_b\le\min(.08,.48b)`$.

#### Without a second large entry

Each small $`g`$ term has positive part at most $`\delta=1-u`$. Using $`g(t)\le.44t`$ and expanding $`D`$ gives

```math
 R\le4u-2-H(u)+(2.44\delta-N(u))b+C_b .
 \tag{11}
```

For $`u\le1/3`$ use $`H\ge.32u`$, $`N\ge.88u`$. The resulting coefficient $`2.44-3.32u`$ is positive, so $`b\le.5`$ gives $`R\le-.70+2.02u<.08`$.

For $`u\ge1/3`$, set $`c_\delta=2.88\delta-.88`$. Now (11) reads

```math
 R\le 2-4\delta-H(u)+c_\delta b+C_b.
 \tag{12}
```

We check (12) also for the vector $`(1+u,2/3,0,0)`$ by setting $`b=2/3,\ C_b=l(2/3)`$. Indeed its one positive low entry also satisfies the estimate used in (11) and $`C_b\le\min(.08,.48b)`$.

* If $`.28\le\delta\le2/3`$, it suffices to show $`H>2-4\delta+(2/3)(c_\delta)_+`$. For $`c_\delta\le0`$ we have $`\delta\le.88/2.88<.5`$, and $`H+4\delta-2=.32/\delta+4\delta-2.16>0`$. For $`c_\delta>0`$ the desired inequality is $`H+2.08\delta>106/75`$. For $`\delta\le.5`$ the left side is at least $`2\sqrt{.32\cdot2.08}-.16>106/75`$. For $`\delta\ge.5`$ it is at least $`2\sqrt{.64\cdot2.4}-.96>106/75`$, by (7).
* For $`0\le\delta\le a`$, $`2-4\delta-H=.08-3.04\delta`$ and $`c_\delta<-.48`$. Since $`C_b\le.48b`$, equality requires $`\delta=b=0`$, so the high entry is two.
* For $`a\le\delta\le.28`$ we have $`c_\delta<0`$. If $`b\ge.28`$, the required strict inequality follows from

```math
 H+4\delta-2-.28c_\delta=.096/\delta+2.7936\delta-1.0016>0 .
```

For the remaining $`b=ja`$ on this same interval, inserting $`C_b`$ and (7) reduces the strict bound to

```math
 .096/\delta+(3.6-2.88b)\delta>1.168-.4b-j(j-1)a^2 .
 \tag{13}
```

The following are rational bounds obtained by substituting $`a=3/35`$.

```math
 \begin{array}{c|rrrr}
 j&0&1&2&3\\ \hline
 \text{lower bound }L\text{ on }3.6-2.88b &3.6&3.353&3.106&2.859
 \\ \text{upper bound }U\text{ on the right of (13)}&1.168&1.134&1.085&1.022
 \\ .384L-U^2&.018176&.001596&.015479&.053372
 \end{array}
```

Thus $`2\sqrt{.096L}>U`$, which proves (13). This completes the verification of (12), with strictness in particular for the auxiliary vector with $`b=2/3`$.

#### With one entry equal to two thirds

Write $`R_*`$ for the value on $`(1+u,2/3,0,0)`$, and use $`b,C_b`$ again for the remaining small entries alone. Here $`b\le.5`$. Adding them gives

```math
 R-R_*\le C_b+(2\delta-N(u)-4/3)b
       +.44b(\delta-2/3)_+-(.88/3)\min(b,\delta).
 \tag{14}
```

Indeed the $`2/3`$ entry reduces the coefficient of $`b`$ from the expansion of $`D`$ by $`4/3`$. The positive parts for the small entries are at most $`(\delta-2/3)_+`$, and the one at $`2/3`$ drops from $`\delta`$ to $`(\delta-b)_+`$. The last term is the exact loss there.

For $`u\ge1/3`$, (12) gives $`R_*<.08`$. The increment (14) is nonpositive since $`C_b\le.48b`$, $`2\delta\le4/3`$ and $`N(u)=.44(1+u)\ge.44\cdot4/3>.48`$.

For $`u\le1/3`$, the base value is

```math
 \begin{aligned}
 R_*&=4u-2+\tfrac43\delta+\tfrac{.16}3+\tfrac{.88}3\delta-H(u)-\tfrac23 N(u)
    \\ &=-.32+\frac{22}{15}u-\frac{136}{75}\frac{u^2}{1-u}.
 \end{aligned}
```

Now $`\delta\ge2/3>b`$ and $`N\ge.88u`$, so (14) is at most $`.08+(.52-3.32u)b`$. This upper bound is affine in $`b`$. At $`b=0`$ it gives

```math
 R\le-.24+\frac{22}{15}u-\frac{136}{75}u^2
 \le-.24+\frac{(22/15)^2}{4(136/75)}<.08.
```

At $`b=.5`$ the constant becomes $`.02`$ and the linear coefficient of $`u`$ is negative. These two strict bounds cover the whole interval and finish the proof of Lemma 2. $`\square`$

## 4. Comparisons and scope

The forbidden union size here is $`2k+3`$. Brown, Erdős and Sós, *Some extremal problems on r-graphs*, Section 4, give a quadratic lower bound when that size is reduced to $`2k+2`$. Their exponent at that parameter is $`(4k-(2k+2))/(k-1)=2`$.

<https://www.renyi.hu/~sos/1973_Some_Extremal_Problems_on_r_Graphs.pdf#page=7>

For **linear** systems, in which any two edges share at most one vertex, Lior Gishboliner and József Solymosi, *A Simple Counting Argument for Dense Linear Hypergraphs*, Theorem 1.1, give the finite forcing threshold $`(k-2)n^2/(16(2k-3))+n/4`$ when $`n\ge2k-3`$. Its quadratic coefficients for $`k=4,5`$ are $`1/40,3/112`$ respectively.

<https://arxiv.org/pdf/2606.25931v1#page=2>

For **simple** systems our earlier component estimate gives those same two quadratic coefficients with a different finite error, and also gives the uniform bound $`21/688`$ for every $`k\ge4`$. Thus the new coefficient improves the comparison for $`k=4,5`$. For $`k\ge6`$ even $`21/688<57/1600\le19(k-3)/1600`$. The new coefficient is strictly below the earlier weighted coefficient for each fixed $`k`$, since $`19/1600<889/74240`$. The finite error in the component argument applies only to that argument.

<https://github.com/1337isnot1337/solved-conjectures/blob/af3bc841457ffbdb07cf9c0cca2fafdaff25f647/research/erdos-1178-densities/COMPONENTS.md>

Peiwei Wu and Qian Peng developed the completion matching and crossed-entry argument for triple systems in *Shadow densities and improved bounds for the Brown–Erdős–Sós (k+3,k)-problem*. The marked estimate of [W] uses this idea with pair multiplicities and larger links. Here the simultaneous sum over two triples leads to a test depending on the other three outside weights as well as the marked weight. The triple-system results have their own hypotheses and constants.

<https://doi.org/10.5281/zenodo.25067086>

<https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L118-L281>

**Provenance and verification.** OpenAI Codex developed the argument and carried out separate written checks of the limiting laws and scalar inequalities. An independent Codex review of the combined argument checked the sampling identities, the endpoint cases of Lemma 2 and the exclusion of equality. The proof builds on the weighted shadow paper by OpenAI Codex and Cinna Davis. The bound concerns fixed $`k`$ and supplies no effective finite error or explicit further saving from strictness. It leaves zero density open. The proof has no formal verification or external peer review. No claim of optimality or exhaustive priority search is intended.

<details>
<summary>Citation</summary>

If you use this proof, please credit OpenAI Codex and Cinna Davis, cite *Two edges in a link at the four-uniform Brown–Erdős–Sós threshold* and the project at <https://itsdavis.com/>, and cite the version of the proof you used. Please credit the earlier results above separately.

</details>
