# A two-row bound from the separate prefix densities

This is a partial answer to [Kamil Bulinski, Question 7.3, p. 29](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29). In particular it gives the conjectured geometric mean for arbitrary starting sets when the two final rows attain their minimum densities at a common width. The two densities can be unequal and the upper one can vanish.

## Statement

Write $`[n]=\{0,\ldots,n-1\}`$ and let $`A,B`$ lie in $`[N]\times[2]`$ with $`(0,0)\in B`$. Sums are ordinary sums in the nonnegative lattice. Write $`S_i`$ for row $`i`$ of a set $`S`$, identified with its set of horizontal coordinates. Define

```math
 \rho_i(S)=\min_{1\le n\le N}\frac{|S_i\cap[n]|}{n},
 \qquad
 \sigma(S)=\min_{1\le n\le N,\ 1\le j\le2}
 \frac{|S\cap([n]\times[j])|}{nj}.
```

**Theorem.** For integers $`0\lt r\lt k`$ put $`q=r/k`$, $`a=1-q`$, $`\alpha=\sigma(A)`$ and

```math
 \gamma=\min\left\{\rho_0(kB),\frac{\rho_0(kB)+\rho_1(kB)}2\right\}.
```

Then

```math
 \boxed{\ \sigma(A+rB)\ \ge\ \alpha^a\gamma^q.\ }
```

The desired second input in Question 7.3 is $`\beta=\sigma(kB)`$. Always $`\gamma\le\beta`$. The theorem gives the conjectured inequality whenever $`\gamma=\beta`$, equivalently whenever one can fix $`1\le b\le2`$ such that every prefix of the bottom and top rows of $`kB`$ has density at least $`b\beta`$ and $`(2-b)\beta`$, respectively. This includes the common-width case by taking that width in the two-row average. There is no bound required on $`\beta/\alpha`$.

The [earlier row bound](ROWS.md) uses the smaller of the two row minima. For instance, let $`B`$ be the entire bottom row, let $`A`$ consist of the origin, and take $`k=2,r=1`$. Then $`\gamma=\beta=1/2`$, the smaller row minimum is zero and $`\alpha=1/(2N)`$. For $`N\gt4`$ this also lies outside the [two-row ratio criterion](LAYERS.md). Section 5 describes the remaining obstacle.

## 1. Simultaneous weights at both ends

Fix a width $`n`$, let $`Q=[n]\times[2]`$, $`P=A\cap Q`$, $`C=(A+rB)\cap Q`$, and $`E=(A+kB)\cap Q`$. We may assume $`\alpha\gamma\gt0`$, so the origin belongs to $`P`$. Join $`u\in P`$ to $`v\in E`$ if $`v-u\in kB`$. Every vertex has a neighbor. Set $`\eta=\alpha^a\gamma^q`$ and

```math
 c_0=c=\frac{|C_0|}{n\eta},\qquad c_1=d=\frac{|C_1|}{n\eta}.
```

**Claim.** There are positive functions $`f`$ on $`P`$ and $`g`$ on $`E`$ with

```math
 \begin{aligned}
 f(u)^a g(v)^q &\ge1 &&\text{on every edge},
 \\ \sum_{u\in P_i} f(u)&\le\alpha n c_i,\qquad
 \sum_{v\in E_i} g(v)\le\gamma n c_i &&(i=0,1).
 \end{aligned}                                                   \qquad (1)
```

In row sums the suppressed second coordinate is understood. A row missing from one end needs no weights there.

To prove this, take the endpoint marginals of any probability law on edges. Denote the endpoints by $`U,V`$ and their row indices by $`I,J`$. Each difference uses at most one summand above row zero. Use $`k-1`$ bottom-row increments and one distinguished increment from $`B`$. Apply the [maximum-entropy argument in Section 2 of the row proof](ROWS.md#2-an-entropy-estimate-with-specified-endpoints) with these marginals. With probability $`a`$ choose $`r`$ ordinary increments uniformly, and with probability $`q`$ choose the distinguished increment and $`r-1`$ ordinary increments uniformly. Every increment is selected with probability $`q`$. The weighted average of the entropies of the partial sums, including $`U`$ and taken separately for each index subset, is at least $`aH(U)+qH(V)`$.

Each partial sum belongs to $`C`$. Its row is $`I`$ in the first group and $`J`$ in the second group. Thus in the first group its entropy is at most $`H(I)+\mathbb E\log|C_I|`$, with the corresponding bound for $`J`$ in the second. This also proves that every row needed at either end has positive capacity. Subtraction gives

```math
 aH(U\mid I)+qH(V\mid J)
 \le a\mathbb E\log|C_I|+q\mathbb E\log|C_J|.                  \qquad (2)
```

For clarity, consider the left side minus the right side of (2) on the edge simplex. The following regularization handles unused rows. Mix the variable edge law with a fixed full-support law in proportion $`\varepsilon`$ and maximize the same difference on these mixtures. Denote the optimizing mixed law by $`\mu`$ and its conditional probabilities by $`p,s`$. The derivative of the difference in a direction of total mass zero is the integral of

```math
 D(u,v)=-a\log(|C_I|p(u))-q\log(|C_J|s(v))
```

against that direction, by differentiation of conditional entropy. Moving the variable law toward any one edge shows that $`D`$ there is at most its average under the variable law. The average under $`\mu`$ is at most zero by (2), and $`D\ge-\log(2n)`$ everywhere. Hence $`D\le\varepsilon\log(2n)/(1-\varepsilon)`$ on every edge. Pass to a convergent subsequence of all row probability vectors as $`\varepsilon`$ decreases to zero. Then

```math
 (|C_I|p(u))^a (|C_J|s(v))^q\ge1
```

on all edges, so the limiting probabilities are positive at every vertex. Use $`f(u)=\alpha n c_I p(u)`$ and $`g(v)=\gamma n c_J s(v)`$. The factors $`\alpha/\eta`$ and $`\gamma/\eta`$ cancel in the weighted product. This proves (1).

## 2. Transport along the two rows

Choose $`1\le b\le2`$ with $`\rho_0(kB)\ge b\gamma`$ and $`\rho_1(kB)\ge(2-b)\gamma`$. On $`[0,1)`$ let $`X(t),Y(t)`$ be the minimum of $`f`$ over starts in the bottom and top rows respectively through column $`\lfloor nt\rfloor`$, including that column. Use $`+\infty`$ for an empty prefix. Put

```math
 p=a/q,\qquad H_0=X^{-p},\quad H_1=Y^{-p},\quad
 H_*=\max(H_0,H_1),
```

with negative powers of infinity zero. Integrals below are over the unit interval. The end budgets give

```math
 c\ge b\int H_0,\qquad
 d\ge(2-b)\int H_*+2(b-1)\int H_1.                         \qquad (3)
```

Indeed, at level $`z\ge0`$ let $`L_i`$ be $`n`$ minus the first column of a row-$`i`$ start with $`f^{-p}\gt z`$, or zero if there is none. Then $`L_i/n`$ is the measure where $`H_i\gt z`$. All its neighbors have $`g\gt z`$. The first bottom start supplies at least $`b\gamma L_0`$ bottom endpoints. If $`L_1\ge L_0`$, the first top start supplies at least $`b\gamma L_1`$ top endpoints. Otherwise count these top endpoints together with those from the first bottom start in the preceding $`L_0-L_1`$ columns, disjointly. The latter use an upper-row prefix of $`kB`$. Thus the number on top is at least

```math
 \gamma\big((2-b)\max(L_0,L_1)+2(b-1)L_1\big).
```

Integrating over $`z`$ proves (3), including the cases of missing starts.

## 3. Allocating the starting mass

Give each start mass $`1/(\alpha n)`$. Process columns from left to right, making that column's mass available before serving demand $`2/n`$ in it. Spend bottom mass first and carry all unused mass forward. The two-row prefix bound guarantees feasibility. Write $`u(t)`$ for $`n`$ times the bottom mass spent in the column containing $`t`$, so $`0\le u\le2`$. At each column boundary $`t`$ the cumulative bottom spending is at least $`t`$. Indeed, if no bottom mass is left, the bottom prefix bound gives this. Otherwise that column spent the entire demand from the bottom and induction applies. Linear interpolation gives the same conclusion everywhere. Write $`\int u=1+e`$ with $`0\le e\le1`$.

Every unit charged pays at least the running minimum on its row. Hence

```math
 c\ge\int uX,\qquad d\ge\int(2-u)Y,\qquad
 c+d\ge2\int\min(X,Y),                                      \qquad (4)
```

with zero expenditure on empty rows. If $`c+d\lt2`$, Jensen's inequality yields $`\int H_*\gt1`$.

The cumulative integral of $`u`$ is at least $`\max(t,2t-1+e)`$, using also the bound $`u\le2`$ on the unspent interval. The latter function is the cumulative integral of $`w`$ equal to one on the first $`1-e`$ units and two on the remainder. Since $`X`$ is nonincreasing, summation by parts gives $`\int uX\ge\int wX`$. Put $`m=2^a-1`$. By Hölder's inequality, (3) and (4),

```math
 1+me=\int w^a=\int(wX)^a H_0^q
 \le c^a(c/b)^q=c/b^q.                                      \qquad (5)
```

In particular $`c\ge1`$ proves the required bottom-row bound at this width. On the top row use $`(2-u)^a\ge2^{-q}(2-u)`$. The same Hölder bound gives

```math
 1-e\le 2^q\int(2-u)^a\le d^a\left(2\int H_1\right)^q.       \qquad (6)
```

Where $`Y`$ is infinite the spending is zero and the integrands in (6) vanish.

## 4. Closing the scalar inequalities

Suppose $`c+d\lt2`$. By (3) and (4), $`d\ge 2-b`$, so $`1\le c\lt b\le2`$. From (5), (6) and (3),

```math
 2^a\le \frac{c}{b^q}+m d^a
           \left(\frac{d-2+b}{b-1}\right)^q
 \lt \frac{c}{b^q}+m(2-c)^a
           \left(\frac{b-c}{b-1}\right)^q.                  \qquad (7)
```

We show the last expression is at most $`2^a`$.

If $`b\ge4/3`$, then $`m\le4^{-q}`$ by $`(2^a-2)^2\ge0`$. Hölder bounds the expression by

```math
 2^a\left(\frac cb+m^{1/q}\frac{b-c}{b-1}\right)^q\le2^a,
```

since $`m^{1/q}\le1/4\le(b-1)/b`$.

If $`1\lt b\le4/3`$, put $`h=c-1`$. Apply weighted arithmetic-geometric mean to $`c^a(c/b)^q`$ and to the other product. The upper bound becomes

```math
 1+m+ah(1-m)-q\frac{b-c}{b}-qm\frac h{b-1}.
```

Here $`1-m=2(1-2^{-q})\le2q\log 2`$ and $`m\ge a\log 2`$, so $`a(1-m)\le2qm`$. The expression is at most $`1+m`$.

This contradicts (7). Thus $`c+d\ge2`$ at every width, proving the theorem.

## 5. Why the weight argument alone cannot finish Question 7.3

Take an odd width $`n\ge3`$, $`A=\{(0,0),(1,1)\}`$, and let $`B`$ consist of even columns on the bottom and odd columns on top. Take $`k=2,r=1`$. Then $`\alpha=1/n`$, $`\beta=1/2`$ and $`\gamma=1/4`$. Inside the box $`kB`$ and $`A+kB`$ both equal $`B`$. Edges from the top start go only to the upper row.

In (1) replace $`\gamma`$ by $`\beta`$ and try budgets $`c=\sqrt{1+1/n}`$, $`d=\sqrt{1-1/n}`$. Take $`f`$ equal to $`c,d`$ at the two starts and $`g`$ equal to $`1/c,1/d`$ on the two end rows. These weights satisfy every edge and budget constraint, yet $`c+d\lt2`$. Thus (1) alone, even with the entire incidence graph, cannot force the desired bound for arbitrary real budgets. The actual intermediate set equals $`B`$ and satisfies the conjecture. This is an obstruction to the relaxation only.

[Exact finite checks](check_imbalance.py) · [Sources and audit](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
