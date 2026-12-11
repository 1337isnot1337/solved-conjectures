# An initial interval of ordinary Turán densities in uniformity five

[Research issue 1413](https://github.com/1337isnot1337/solved-conjectures/issues/1413) · [Sources and checks](REVIEW.md) · [Exact arithmetic](interval_check.py)

**Partial theorem.** Write $`\alpha_r=r!/r^r`$. There is an absolute $`\eta>0`$ such that for every integer $`r\ge5`$ the interval

```math
[\alpha_r,(1+\eta)\alpha_r]
```

consists of ordinary Turán densities of families of simple $`r`$-graphs. Every point of this closed interval is a non-jump.

[Mubayi's question, as reported by Gu, p. 8](https://zenodo.org/records/22667633), asks whether the whole interval from $`\alpha_r`$ up to one consists of non-jumps for each $`r\ge5`$. [Li and Liu, Theorems 1.1 and 3.1](https://arxiv.org/pdf/2610.07049v2#page=2), give the full result for sufficiently large $`r`$, the range from $`2\alpha_r`$ up for every $`r\ge3`$, and, crediting Li, Liu and Mubayi, an initial interval for $`r\ge10`$. Our advance concerns **five through nine**. In particular, jumps cannot return arbitrarily close above the first non-jump in any uniformity in the question. The intermediate densities outside our interval remain undecided here.

## The role of the shared triples

For a simple $`r`$-graph $`H`$ use the polynomial and maximum

```math
P_H(x)=\sum_{e\in H}\prod_{i\in e}x_i,\qquad
L(H)=\sup_{\substack{x\ge0\\ \sum x_i=r}}P_H(x).
```

An edge has maximum one. The usual normalized Lagrangian is $`\alpha_r L(H)`$. We allow countably many vertices and summable weights. Finite induced subgraphs exhaust the supremum by truncation and rescaling.

The 10-uniform construction of [Li and Liu, Section 3.1](https://arxiv.org/pdf/2610.07049v2#page=10) uses blocks of four consecutive cyclic weights as coefficients of quartic polynomials. We use their cubic polynomials directly on the small-mass set of [Gu's 5-graph](https://zenodo.org/records/22667633). To weight the list without increasing the edge size, we split one selector into many vertices. On a few triples common to both of Gu's cubics we change the bipartition of the vertices that accompany the triple. The resulting squares force the selector weights to become equal to first order. This is the step that makes the interval construction work already at five.

### The input from Li and Liu

Here is the precise part of [Li and Liu v2, Section 3.2, Theorem 3.6, the list following its proof and Claim 3.11(i)–(ii)](https://arxiv.org/pdf/2610.07049v2#page=15) we use. Put $`\mathcal A=\{10,\ldots,48\}`$, $`\Omega=\mathcal A^{\mathbb N}`$, and fix

```math
Q=(153\cdot10^6+31)2^{16}+1,\qquad
K=[1-10^{-4},1+10^{-4}]^Q .
```

For each $`\omega\in\Omega`$ there are $`Q`$ simple 3-graph polynomials $`D_j^\omega`$ on a common countable set, repetitions allowed, each of maximum one at total mass three. Write

```math
B_\omega(\theta)=
\sup_{\substack{y\ge0\\\sum y_i=3}}
\sum_{j=1}^Q\theta_j D_j^\omega(y).
```

* $`0\le B_\omega(\theta)\le\sum_j\theta_j`$ for nonnegative coefficients. The function is homogeneous and 1-Lipschitz in the $`\ell^1`$ norm.
* On $`K`$, among words beginning with a finite string $`p`$, the pointwise extremes occur at $`p10^\infty`$ and $`p48^\infty`$, in increasing order. Their difference tends to zero uniformly on $`K`$ as the prefix length grows, uniformly in the prefix. For consecutive next digits the intervals overlap pointwise, with
  $`B_{p(d+1)10^\infty}(\theta)\le B_{pd48^\infty}(\theta)`$.
* $`0\lt B_{10^\infty}(\mathbf1)\lt B_{48^\infty}(\mathbf1)`$.

For clarity, the cited list is taken **before** coning. Adjoining one common vertex as in that paper preserves the maximum of every weighted sum, since $`\max_{0\le z\le4}z((4-z)/3)^3=1`$. Thus the same coefficient formula holds. In (3.10) its only word dependence is through a strictly increasing function of their $`t_\omega(s)`$, with $`9.99\le s\le10.01`$. The comparisons and uniform convergence follow from Claim 3.11 and its proof. We do not use their estimate for the 10-uniform maximum.

## Building the 5-graph

Take $`n\ge\max(Q,3)`$. We use vertex names also for their weights. One set of vertices, the core, consists of $`c`$, two lists $`a_i,b_i`$ indexed cyclically from 1 to $`n`$, and the component vertices of weights $`y`$. Use Gu's cubics, with

```math
\begin{aligned}
A&=\sum_i a_i,\qquad B=\sum_i b_i,\qquad D=\sum_i y_i,\\[2pt]
P_1&=\sum_i a_i(c+b_i)(B-b_i+D),\\[2pt]
P_2&=\sum_i b_i(c+a_{i+1})(A-a_{i+1}+D).
\end{aligned}
```

Each is simple since its pivot determines the index and the two factors have disjoint supports. Crucially, for $`1\le j\le Q`$ the triple of weight $`h_j=a_j b_{j+1}c`$ occurs **in both** cubics. In the second it uses pivot $`b_{j+1}`$, and the vertex indexed by $`j`$ is distinct from the excluded vertex indexed by $`j+2`$.

The second set consists of $`w_0,w_1,v,u_1,\ldots,u_Q`$. Write $`w=w_0+w_1`$, $`u=\sum_j u_j`$, $`q=u+v`$. First take the 5-graph with polynomial $`w(uP_1+vP_2)`$. Make the following two changes.

1. Above the triple of weight $`h_j`$, the available pairs form the complete bipartite graph between $`\{w_0,w_1\}`$ and $`\{v,u_1,\ldots,u_Q\}`$. Exchange $`w_0`$ and $`u_j`$ between its parts. Do this on each of the $`Q`$ indicated triples, leaving all others unchanged.
2. For each $`j`$, add the edges consisting of $`v,u_j`$ and any triple of $`D_j^\omega`$.

The second change uses only triples supported on the component vertices, disjoint from the triple lists in the first step. Repetitions among the cubic polynomials use different pairs. We therefore have a simple 5-graph.

### A compact maximum and a test weighting

Every edge uses three core vertices and two vertices of the second set. By homogeneity and AM–GM we may maximize with

```math
A+B+c+D=3,\qquad w+q=2 .
```

Put $`x=q-1`$, so $`wq=1-x^2`$. Let $`s=u/q`$ when $`q>0`$ and take any $`s\in[0,1]`$ otherwise. Define

```math
\begin{aligned}
m&=s(1-s),\qquad d=D/3,\qquad \Delta=1-sP_1-(1-s)P_2,\\[2pt]
H&=\sum_{j=1}^Q h_j,\qquad
J=\sum_{j=1}^Q h_j(w_1+u_j-1)^2 .
\end{aligned}
```

The new pair weight above the indicated triple is $`1-(w_1+u_j-1)^2`$. Optimizing over the distribution of $`D`$ on the component vertices now gives the following exact expression for the supremum.

```math
\begin{aligned}
V_n(\omega)&=\max\big\{1-(1-x^2)\Delta-x^2(1-H)-J+R\big\},\\[2pt]
R&=v d^3 B_\omega(u_1,\ldots,u_Q)\le m(1+x)^2d^3 .
\end{aligned}
```

The outer maximum is over a finite compact domain, with $`s`$ included as a variable satisfying $`qs=u`$. All terms are continuous there. The coefficient $`d^3`$ rescales from total mass three. Also

```math
H\le ABc\le (1-d)^3.
```

Set $`a_i=b_i=D=1/n`$, $`c=1-1/n`$, $`u=v=1/2`$, $`w=1`$, and $`u_j=w_0=1/(2Q)`$. Then $`P_1=P_2=1`$ and $`J=0`$. This proves

```math
V_n(\omega)\ \ge\ 1+\frac{B_\omega(\mathbf1)}{108Qn^3}>1 .
```

## Bounds at any maximizing point

### A strict deficit bound

Write $`\delta_A=A-1`$, $`\delta_B=B-1`$. As in Gu, completing the squares gives

```math
\begin{aligned}
h_A&=D+\delta_A+\delta_B/2,\qquad h_B=D+\delta_B+\delta_A/2,\\[2pt]
E&=s\sum_i a_i(b_i-h_B)^2+(1-s)\sum_i b_i(a_{i+1}-h_A)^2,\\[2pt]
\Delta&=s\frac{4-A}{4}\delta_A^2+(1-s)\frac{4-B}{4}\delta_B^2+E\ge0.
\end{aligned}
```

Since $`V_n(\omega)>1`$, we must have $`R>0`$, so $`m,d,q>0`$. As $`1-H\ge1-(1-d)^3\ge d`$ and $`R\le d^3`$, we get $`x^2 d\lt d^3`$, hence $`|x|\lt d\le1`$.

Suppose $`\Delta\ge mD^3/10`$. Using $`1-H\ge d^3`$ and $`4m\le1`$ gives

```math
\begin{aligned}
V_n(\omega)-1
&\le m d^3\left((1+x)^2-4x^2-\frac{27}{10}(1-x^2)\right)\\[2pt]
&=-\frac{m d^3}{10}(1-x)(17-3x)\le0.
\end{aligned}
```

This proves $`\Delta\lt mD^3/10`$ independently of the tree parameter. We will also use $`J\lt R\le d^3`$.

### Every cyclic weight is positive and comparable to the small mass

We adapt [Gu, Lemmas 4 and 5](https://zenodo.org/records/22667633) to a cycle with a small minimum. Write $`S=|\delta_A|+|\delta_B|`$. Since $`(4-A)/4\ge(1+D)/4\ge D/3`$ and likewise for $`B`$, weighted Cauchy–Schwarz gives

```math
\Delta\ge mDS^2/3+E.
```

Thus $`S\lt 11D/20`$. In particular $`D\le1+S`$ gives $`D\lt20/9`$, and $`A+B\ge2-S>7/9`$. Both $`h_A,h_B`$ lie in $`[D-S,3/2]`$, since $`h_A=(A+D-c)/2`$ and similarly for $`h_B`$.

Form the cyclic list $`z=(a_1/h_A,b_1/h_B,\ldots,a_n/h_A,b_n/h_B)`$. Its entries sum to more than $`1/2`$. Suppose its minimum is at most $`1/100`$. We claim that

```math
\sum_i z_i(1-z_{i+1})^2\ge2/9
```

with indices taken cyclically. If all entries are below $`1/3`$, this follows by bounding the squared factors below by $`4/9`$. Otherwise start at an entry at least $`1/3`$ and sum up to the first minimum, using Gu's inequality $`x(1-y)^2\ge f(x)-f(y)`$ for $`x,y\ge0`$, where $`f(x)=(1-\max(1-x,0)^2)/2`$. This gives at least $`5/18-1/100>2/9`$.

Each summand contributes to $`E`$ with a factor of at least $`m(D-S)^3`$. Consequently, writing $`\rho=S/D`$,

```math
\frac{\Delta}{mD^3}\ge\frac{\rho^2}{3}+\frac{2(1-\rho)^3}{9}
\ge\frac{13-5\sqrt5}{18}>\frac1{10}.
```

The minimum on $`[0,1]`$ occurs at $`(3-\sqrt5)/2`$. This contradiction shows that **each** $`a_i,b_i`$ exceeds $`9D/2000`$. In particular $`D=O(1/n)`$.

### The total weight of the component vertices

The completed squares, using $`4-A,4-B\ge1`$ and $`s,1-s\ge m`$, give $`S=O(D^{3/2})`$. Since all cyclic weights exceed $`9D/2000`$, we can divide out the preceding weight in the energy estimate to obtain

```math
\sum_i \big((a_i-h_A)^2+(b_i-h_B)^2\big)=O(D^2).
```

By Cauchy–Schwarz, $`|A-nh_A|=O(\sqrt n D)`$. As $`A=1+O(D^{3/2})`$, $`h_A=D+O(D^{3/2})`$ and $`D=O(1/n)`$, it follows that

```math
nD=1+O(n^{-1/2}),\qquad c=1+O(1/n).
```

### The exchanged pairs force the coefficients into the box

For large $`n`$, $`h_j\ge(9D/2000)^2/2`$. The bound $`J\lt d^3`$ thus yields

```math
|w_1+u_j-1|=O(\sqrt D)
\quad\text{for all }1\le j\le Q.
```

In particular $`u_j=u/Q+O(n^{-1/2})`$, by subtracting the mean. The denominator $`u`$ stays uniformly positive for fixed $`Q`$. Indeed $`B_\omega(\mathbf1)\ge1`$ by using one edge of one component. Comparing the test weighting with $`R\le uvD^3/27`$ gives $`uv\ge1/(4Q(nD)^3)`$, and $`v\le2`$. Therefore

```math
\theta_j=Qu_j/u=1+O_Q(n^{-1/2}).
```

These estimates are uniform in $`\omega`$ and apply to **every** maximizer. For all sufficiently large $`n`$ we may restrict the maximum to a common compact domain by requiring $`u\ge1/(64Q)`$ and $`\theta\in K`$.

On this domain $`R=uvD^3 B_\omega(\theta)/(27Q)`$. At a maximizer $`uv\le(1+x)^2/4\le(1+O(1/n))/4`$. Using the Lipschitz bound and the test weighting gives the uniform asymptotic formula

```math
V_n(\omega)=1+\frac{B_\omega(\mathbf1)+O_Q(n^{-1/2})}{108Qn^3}.
```

## From cycles to an interval

Fix a sufficiently large $`n`$ and use the common compact domain just obtained. At each point of it, dependence on $`\omega`$ is through a nonnegative multiple of $`B_\omega(\theta)`$, by homogeneity. The multiplier is bounded independently of the word. The pointwise prefix comparisons therefore persist after maximization, as does uniform shrinking of the widths. In detail, the interval

```math
[V_n(p10^\infty), V_n(p48^\infty)]
```

is covered by the intervals for its one-digit extensions. The first child starts at the left endpoint, the last ends at the right endpoint, and consecutive children overlap. Repeatedly choose an extension whose interval contains a given target value. The infinite word so obtained has that value because the nested interval widths tend to zero. Hence the full interval with empty prefix lies in the closure of the finite $`L`$-values.

For consecutive $`n`$ these intervals eventually overlap. In fact, if $`B_-`$ and $`B_+`$ denote the two strict extremes at $`\mathbf1`$, the endpoints minus one, multiplied by $`108Qn^3`$, tend to $`B_-`$ and $`B_+`$ respectively. The same two limits hold for the next interval with **the same multiplier**, since $`n/(n+1)\to1`$. The intervals approach one from above, and one is itself realized by a single edge. Thus the closure contains $`[1,1+\varepsilon]`$ for some $`\varepsilon>0`$.

For every $`r>5`$ adjoin $`r-5`$ new vertices common to all edges. This preserves $`L`$ by AM–GM, with optimum at old total mass five and unit mass on each new vertex. By [Liu and Pikhurko, Theorem 2.1](https://arxiv.org/pdf/2605.25914#page=4), the closure of the finite normalized Lagrangians equals the set of ordinary family Turán densities. This proves the density assertion.

To see the non-jump conclusion directly, take $`\eta=\varepsilon/2`$. For any $`x`$ in the stated interval and any proposed jump size $`\delta>0`$, choose a finite graph with normalized Lagrangian $`\lambda`$ strictly between $`x`$ and $`x+\delta`$. Blow-ups with class proportions approaching optimal weights have densities tending to $`\lambda`$. In every induced subgraph on $`k`$ vertices the density is at most $`\lambda k^r/(k)_r`$, by using the induced class proportions in the Lagrangian. Here $`(k)_r=k(k-1)\cdots(k-r+1)`$. Choose $`k`$ sufficiently large that this upper bound is below $`x+\delta`$. Arbitrarily large blow-ups then exceed $`x`$ by at least $`(\lambda-x)/2`$ and avoid the required density on $`k`$ vertices. This rules out the jump. $`\square`$
