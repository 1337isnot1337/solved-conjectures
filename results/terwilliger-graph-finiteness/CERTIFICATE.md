# Integer comparison for seven common neighbors

This is part of the [proof](PROOF.md). The [checker](check.cpp) uses the notation of Sections 3–5 there. It compares necessary inequalities. It does not enumerate graphs or assume an upper bound on their orders.

## 1. Elementary estimates

Write $`S(R)=|R|+2|E(R)|`$ for a graph $`R`$. Every common neighborhood $`H_{xy}`$ has order $`L`$ and

```math
H_0+S(H_{xy})\ge0,\qquad H_0=6(k-L-1)-L^2 .
```

In every induced subgraph nonadjacent pairs have at most $`h=5`$ common neighbors. Deleting a maximal clique of size $`s`$ from a graph on $`v`$ vertices therefore removes at most $`s^2+10(v-s)`$ from $`S`$. If $`s`$ is the clique number, one may replace 10 by $`2\min(5,s-1)`$.

We will also use a degree estimate from [Chen, equation (43)](https://arxiv.org/pdf/2610.36620v2#page=26). Given clique number at most $`s`$, if the minimum degree $`d_0`$ exceeds $`\max(s,h)`$ then

```math
(d_0-s)(d_0-h+1)\le2h(v-d_0-1). \qquad (12)
```

Indeed, consider the neighborhood of a vertex of degree $`d_0`$. Count missing degrees there, the numbers of other vertices of the neighborhood missed by its members. Each missing degree is at most the corresponding number of neighbors outside the closed neighborhood. Hence the total is at most $`h(v-d_0-1)`$. At a nonedge the two missing degrees sum to at least $`d_0-h+1`$, since the endpoints have at most $`h-1`$ common neighbors inside. Vertices with missing degree strictly less than half this bound form a clique. This proves (12).

To forbid three maximal cliques with orders in $`[t,u']`$, reveal them successively. If the numbers of new vertices are $`x_0,x_1,x_2`$, then

```math
t-ih\le x_i\le u',\qquad x_3=L-x_0-x_1-x_2\ge0,\qquad
0\le H_0+\sum_{i=0}^3(x_i^2+2ihx_i). \qquad (13)
```

A later vertex sees at most $`h`$ vertices of each earlier clique. The last expression is convex, so the maximum on the box cut by the sum constraint occurs at a vertex. It suffices to place two of the first three variables at endpoints, and the third at an endpoint or at the remaining available size. The routine `exclude_three` returns true if all feasible vertex values are strictly negative, including the case of an empty region.

## 2. The finite range

For $`L<1000`$, use the largest integer $`k\ge L+2`$ satisfying

```math
10k\le L^2-7(L+4),\qquad
2\mid kL,\qquad 7\mid k(k-L-1).
```

Skip an empty range. These are necessary by (1), local handshaking and counting edges from the neighbors of one vertex to the vertices at distance two. Noncompleteness forces $`k\ge L+2`$. Increasing an admissible $`k`$ only raises $`H_0`$ and weakens the comparison (11) for nonnegative costs.

### Edge estimates and clique sizes

`small_edges` computes an upper bound $`S[v,s]`$ on $`S(R)`$ for order $`v`$ and clique number at most $`s`$. The empty case is zero. In the case of clique number exactly $`s`$, use the smaller of

```math
\begin{aligned}
&s^2+2\min(h,s-1)(v-s)+S[v-s,\min(v-s,s)],\\ &2d_0+1+S[v-1,\min(v-1,s)] ,
\end{aligned}
```

where $`d_0`$ in the second line is the largest permitted minimum degree from (12) and the exception $`d_0\le\max(s,h)`$. The two lines delete a maximum clique and a vertex of minimum degree respectively. Take the maximum with $`S[v,s-1]`$ for smaller clique numbers.

Given a maximal clique of order $`b`$ in $`H_{xy}`$, delete it. A lower bound $`j(b)`$ on the clique number of the remainder is the least positive $`j`$ with

```math
0\le H_0+b^2+10(L-b)+S[L-b,j]. \qquad (14)
```

All uses have $`b<L`$. If impossible set $`j(b)=L+1`$. Extending a maximum clique of the remainder to a maximal clique in $`H_{xy}`$, then restoring $`x,y`$, gives a different maximal clique in $`G`$ of size parameter at least $`j(b)`$. This is the source of property 3 of the proof. For the original uncovered edge the maximum clique in $`H_{xy}`$ must have order at least the first $`a_0`$ with $`H_0+S[L,a_0]\ge0`$ and $`j(a_0)\le a_0`$. If no such order is at most $`u=\lfloor(L+5)/2\rfloor`$, there is no uncovered edge.

For each $`a`$ in (5), the order $`n`$ of a largest clique remaining after deleting the initial clique section satisfies $`j(a)\le n\le\min(r,u)`$, where $`r=L-a`$. Skip empty intervals. Take as $`T`$ the least integer starting at 10 for which (13) forbids three orders in $`[T,L]`$. Try cutoffs $`t`$ between 10 and $`\min(T,j(a))`$. The test accepts a cutoff only if

* (13) forbids three orders in $`[t,u']`$ for $`u'=\min(u,r+5)`$,
* $`j(b)\ge T`$ for every $`t\le b\le u'`$,
* the common tangent test below succeeds.

This proves properties 1–3 for the selected cutoff. The code checks the basic ranges, including $`a_0>h`$ and $`T\le u`$, whenever there is a possible uncovered edge.

### The costs for one or two partners

In $`H_{xy}`$, remove the $`a`$ points of $`A`$, then the $`n`$ new points of a partner with maximum outside order. Put $`w=r-n`$. This leaves $`w`$ points with clique number at most $`n`$. In the single-partner case this clique number is also less than $`t`$, since a clique of order at least $`t`$ there would extend to another partner. Each point of the last group sees at most five points in each of the removed cliques. Thus an upper bound on (4) is

```math
D=H_0+a^2+n^2+10n+20w+S[w,c], \qquad (15)
```

where $`c=\min(w,n,t-1)`$ in the single case and $`c=\min(w,n)`$ otherwise. A negative $`D`$ excludes the case.

**Single partner.** Use $`n\le b\le\min(u',n+5)`$, skipping $`j(b)>L-b`$. Take $`m=b-n+1`$ and $`M`$ the minimum of $`i+j(i)`$ on $`t\le i\le u'`$. Then

```math
X\ge n\sqrt{j(b)+1},\qquad
Q\le2D+\mathcal B+\frac92(m-1)w ,
```

where $`\mathcal B`$ is (7), reduced using (8) if applicable.

**Two partners.** Let the second have outside order $`n'\le n`$. We have $`n'\ge t-5`$, and at most five points outside $`A`$ belong to both partners because their intersection includes $`x,y`$. In particular $`n\le r-t+10`$. The three-clique bound gives $`a+2t\le L+10`$. The number $`N`$ of retained list entries lies in $`[n+t-15,r]`$. Put $`J_*`$ equal to the minimum of $`j(b)+1`$ on $`[t,\min(u',n+5)]`$. Then

```math
X\ge N\sqrt{J_*},\qquad Q\le2D+45r+\frac{99}{2}N.
```

Indeed, (9) costs at most $`45(2r-n-n')/2\le 45(2r-N)/2`$, and Section 4 costs at most $`72N`$. Both sides of the tangent comparison are affine in $`N`$, so the two endpoints suffice.

### One tangent for all states at the seed

Write $`Q_2`$ for twice the indicated cost bound. In either case the lower bound for $`X`$ has the form $`N\sqrt J`$. Use $`z=N\lfloor128\sqrt J\rfloor`$, and seek $`P=p/128`$ with positive integer $`p`$. A sufficient condition for (11) is

```math
(p-z)^2\le z^2-\left\lfloor \frac{kQ_2\cdot128^2}{a+1}\right\rfloor-1 .
```

The subtraction of one ensures strictness. `Tangent::add` intersects the resulting integer intervals over all states and both possible numbers of partners. The selected cutoff must leave a nonempty interval. It is essential that $`p`$ be the same for every ordered pair of vertices in the initial clique.

## 3. The unbounded range

Here are the enclosures used by `infinite_part`. For $`L\ge1000`$ multiply all sizes by $`\gamma=1000/L\in(0,1]`$. The total size becomes $`G_0=1000`$. Use

```math
k\gamma^2\le G_0^2/10,\qquad
H_0\gamma^2\le -400000-10200\gamma .
```

These follow directly from (1). All the rounding below makes the tests weaker.

### A table in scaled units

`scaled_edges` computes $`F[m,s]`$ bounding $`\gamma^2 S(R)`$ for order at most $`m/\gamma`$ and clique number at most $`s/\gamma`$. Always cap the bound at $`m^2`$. For $`1\le s\le\min(m,35)`$ use

```math
m\left(35+\left\lfloor\sqrt{35^2+40m}\right\rfloor+2\right).
```

Indeed, (12) gives $`d_0^2-s_0d_0\le 2hv`$ when it applies, with $`s_0`$ the actual clique number. Thus the minimum degree in every induced subgraph, times $`\gamma`$, is at most $`(35+\sqrt{35^2+40m})/2`$. The exceptional degrees in (12) also meet this bound. Remove minimum-degree vertices successively, allowing for the order term and rounding.

For $`35<s\le m`$, either the clique number in scaled units is at most $`s-1`$, or deleting a largest clique leaves scaled order at most $`r'=m-s+1`$. Use

```math
\max\{F[m,s-1],\ s^2+10r'+F[r',\min(r',s)]\}.
```

This includes all cross edges because $`10\gamma r'\le10r'`$. The row at $`m=0`$ is zero.

### Size intervals

For a size parameter $`b`$ write $`i=\lfloor\gamma b\rfloor`$. The remaining scaled order in (14) is at most $`1000-i`$. The terms $`-10200\gamma+10\gamma(1000-i)`$ can be dropped for an upper bound. Define $`j_i`$ as one less than the least positive $`s\le 1000-i`$ for which

```math
-400000+(i+1)^2+F[1000-i,s]\ge0 .
```

If none exists, use the impossible value 1001. The ceiling of the actual scaled remaining clique number satisfies the comparison. Thus $`j_i`$ is a lower bound for its floor.

At the uncovered edge the floor of the scaled maximum clique order in $`H_{xy}`$ must satisfy $`j_i\le i`$ and $`i\le503`$. The first possible index is 437. By (5) the floor $`a_*=\lfloor\gamma a\rfloor`$ is between 437 and 568. Every partner has $`\gamma b\le503`$.

Use $`\gamma t=180`$. For each initial index the code checks $`j_{a_*}\ge180`$. To exclude three orders in the scaled interval $`[180,503]`$, use (13) with the overlap allowance 5, total 1000 and constant $`-400000`$. Indeed the scaled overlap is at most 5 and the coefficient on the cross terms can be bounded using $`\gamma\le1`$. The largest upper bound in (13) is $`-872`$. Also $`j_i\ge350`$ for $`180\le i\le503`$. Three cliques of scaled order at least 350 through the same edge would contradict $`1050>1000+10`$ in the common neighborhood. These checks give properties 1–3 with $`\gamma T=350`$.

### Comparing the intervals

Let $`A=a_*`$, $`B=\lfloor\gamma n\rfloor`$, $`R=1000-A`$ and $`W=R-B`$ in this section only. Use all integers $`j_A\le B\le\min(R,503)`$. Thus $`\gamma w\le W`$. Put

```math
K_0=-400000+(A+1)^2+(B+1)^2,\qquad
c_0=10(B+1)+20W-10200.
```

For one partner put $`K_1=K_0+F[W,\min(W,180)]`$. By (15), $`\gamma^2D\le K_1+\gamma c_0`$, using $`D`$ here for the bound with the actual remaining graph in place of the finite table. Drop this case if $`K_1+\max(0,c_0)<0`$. Define

```math
J_1=\min_{B\le i\le\min(503,B+5)}j_i,\qquad
M_*=\min_{180\le i\le503}(i+j_i).
```

These intervals include the actual sizes since $`0\le b-n\le5`$. If $`B+M_*>1010`$, use $`\mathcal B_*=36(B+1)+50W`$ by (8). Otherwise use $`\mathcal B_*=72(B+1)`$. After multiplying (9) by $`\gamma^2`$ it costs at most $`45\gamma W/2`$. We obtain

```math
\gamma^{3/2}X\ge B\sqrt{J_1},\qquad
2\gamma^2 Q\le Q_2^*:=4K_1+\max(0,4c_0+2\mathcal B_*+45W).
```

For two partners require $`B\le R-180+10`$. Set $`K_2=K_0+W^2+\max(0,c_0)`$, and drop the case if $`K_2<0`$. Now $`J_2`$ is the minimum of $`j_i`$ from 180 through $`\min(503,B+5)`$. Since $`\gamma N\ge B+165`$ and $`N\le r`$, use

```math
\gamma^{3/2}X\ge (B+165)\sqrt{J_2},\qquad
2\gamma^2 Q\le Q_2^*:=4K_2+234R .
```

The last bound even allows $`72r`$ for Section 4 and $`45r`$ for (9).

Use the same tangent throughout this range, $`\gamma^{3/2}P=270\sqrt{1000}`$. For lower bound $`N_*\sqrt J`$ on the scaled $`X`$ above, the code checks

```math
Y=540 N_*\left\lfloor\sqrt{1000J}\right\rfloor-270^2\cdot1000>0,
\qquad 10AY>1000^2 Q_2^*.
```

These suffice for (11) because $`\gamma d\ge A`$ and $`k\gamma^2\le1000^2/10`$.

## 4. Reproduction

Run from this directory using a C++17 compiler.

```sh
c++ -std=c++17 -O2 -Wall -Wextra check.cpp -o /tmp/terwilliger-seven
/tmp/terwilliger-seven
```

The expected output is

```text
Below 1000 checked 978 parameter bounds, 60347 seed sizes and 31655567 tangent constraints.
For L >= 1000 checked 21024 scaled constraints, seed bins 437 through 568, minimum integer gap 7752064000.
```

The square root routine bisects between integer bounds. Only nonnegative quantities enter the divisions used for the tests. In the initial degree cap a negative numerator can round toward zero, which still skips that degree range. Signed 64-bit arithmetic suffices. For example the finite bounds have $`k<100000`$, $`N,J\le1000`$, $`Q_2<10^7`$ by (15) and the displayed costs. Thus $`kQ_2\cdot128^2<2\cdot10^{16}`$ and $`z^2<2\cdot10^{13}`$. In the scaled comparison $`0\le A,N_*,J\le1000`$ whenever a state is possible, and even allowing the sentinel 1001 leaves both final products below $`10^{14}`$. The code checks the strict inequalities without relying on assertions.
