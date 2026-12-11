# An initial interval of ordinary Turán densities in uniformity six

[Research issue 1413](https://github.com/1337isnot1337/solved-conjectures/issues/1413) · [Sources and checks](INTERVAL-AUDIT.md) · [Exact arithmetic](interval_check.py)

**Partial theorem.** Write $`\alpha_r=r!/r^r`$. There is an absolute $`\eta>0`$ such that for every integer $`r\ge6`$ the interval

```math
[\alpha_r,(1+\eta)\alpha_r]
```

consists of ordinary Turán densities of families of simple $`r`$-graphs. Every point of this closed interval is a non-jump.

[Mubayi's question, as reported by Gu, p. 8](https://zenodo.org/records/22667633), asks whether the whole interval from $`\alpha_r`$ up to one consists of non-jumps for each $`r\ge5`$. [Li and Liu, Theorems 1.1 and 3.1](https://arxiv.org/pdf/2610.07049v2#page=2), give the full result for sufficiently large $`r`$, the range from $`2\alpha_r`$ up for every $`r\ge3`$, and, crediting Li, Liu and Mubayi, an initial interval for $`r\ge10`$. Our advance concerns **six through nine**. We leave five and the intermediate densities outside our interval undecided.

## How the construction saves four vertices

For a simple $`r`$-graph $`H`$ use the polynomial and maximum

```math
P_H(x)=\sum_{e\in H}\prod_{i\in e}x_i,\qquad
L(H)=\sup_{\substack{x\ge0\\ \sum x_i=r}}P_H(x).
```

An edge has maximum one. The usual normalized Lagrangian is $`\alpha_r L(H)`$. We allow countably many vertices and summable weights. Finite induced subgraphs exhaust the supremum by truncation and rescaling.

The 10-uniform construction of [Li and Liu, Section 3.1](https://arxiv.org/pdf/2610.07049v2#page=10) uses blocks of four consecutive cyclic weights as coefficients of quartic polynomials. We use **one** cyclic weight per coefficient. We also use their cubic polynomials directly, on the same set of vertices that supplies the small mass in [Gu's cycle](https://zenodo.org/records/22667633). Thus each new edge uses two selectors, one cyclic vertex and three vertices from this set. The issue is to prove that a maximizing weighting cannot improve on the intended scale by concentrating on a few of those cyclic vertices.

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

## The six-uniform polynomial

Fix $`n\ge Q`$. Take distinct vertices with weights $`t_1,t_2,u,v,c`$, two cyclic lists $`a_i,b_i`$ indexed from 1 to $`n`$, and the component vertices of weights $`y`$. Write

```math
A=\sum_i a_i,\quad B=\sum_i b_i,\quad D=\sum_i y_i .
```

First define the core on the last groups at total mass $`A+B+c+D=3`$, with $`a_{n+1}=a_1`$. Use Gu's cubics

```math
\begin{aligned}
P_1&=\sum_i a_i(c+b_i)(B-b_i+D),\\[2pt]
P_2&=\sum_i b_i(c+a_{i+1})(A-a_{i+1}+D).
\end{aligned}
```

Allow a common scale factor $`\ell`$ on the core. The six-uniform polynomial at total mass $`t_1+t_2+u+v+3\ell=6`$ is

```math
P=t_1t_2\ell^3(uP_1+vP_2)
   +uv\ell^4\sum_{j=1}^Q a_jD_j^\omega(y).
```

Here $`\ell`$ scales weights and is not a vertex. Each first-term edge uses both $`t`$-vertices and one selector. The pivot in each cubic and the disjoint sets in its two factors specify each monomial uniquely. The other edges use both selectors and have distinct $`a_j`$ for different list positions. All edges are simple, even when list entries coincide.

Write $`V_n(\omega)`$ for the supremum. With $`q=u+v`$, $`s=u/q`$ (arbitrary if $`q=0`$), and $`m=s(1-s)`$, optimizing over the distribution of $`D`$ gives a finite-dimensional maximization over a compact domain. The objective is continuous.

```math
\begin{aligned}
F&=t_1t_2 q\ell^3,\qquad \Delta=1-sP_1-(1-s)P_2,\\[2pt]
R&=m q^2\ell^4\frac{D^3}{27}B_\omega(a_1,\ldots,a_Q),\\[2pt]
V_n(\omega)&=\max\{F(1-\Delta)+R\}.
\end{aligned}
```

Gu's equal-weight test with $`t_1=t_2=q=\ell=1`$, $`s=1/2`$, $`a_i=b_i=D=1/n`$ and $`c=1-1/n`$ has $`P_1=P_2=1`$. Consequently

```math
V_n(\omega)\ \ge\ 1+\frac{B_\omega(\mathbf1)}{108 n^4}>1.
```

## Concentration at a maximizer

Our goal is the following uniform expansion as $`n\to\infty`$.

```math
V_n(\omega)=1+\frac{B_\omega(\mathbf1)+O_Q(n^{-1/2})}{108 n^4}.
```

We must also show that every maximizer has $`(na_1,\ldots,na_Q)\in K`$ eventually. The error bounds below are independent of the word.

### The share of the extra term

Work at any maximizing point and write $`V=V_n(\omega)`$. Completing the squares as in Gu gives, with $`\delta_A=A-1`$, $`\delta_B=B-1`$,

```math
\begin{aligned}
h_A&=D+\delta_A+\delta_B/2,\qquad h_B=D+\delta_B+\delta_A/2,\\[2pt]
E&=s\sum_i a_i(b_i-h_B)^2+(1-s)\sum_i b_i(a_{i+1}-h_A)^2,\\[2pt]
\Delta&=s\frac{4-A}{4}\delta_A^2+(1-s)\frac{4-B}{4}\delta_B^2+E\ge0.
\end{aligned}
```

We have $`F\le1`$ by AM–GM. Also

```math
R\le \left(\frac q2\right)^2(\ell A)\left(\frac{\ell D}{3}\right)^3
\le \left(\frac q2\right)^2\left(\frac{3\ell}4\right)^4\le1,
```

since $`B_\omega(a_1,\ldots,a_Q)\le A`$, $`A+D\le3`$ and $`q+3\ell\le6`$. Thus **both** terms are positive. Put $`z=R/V\in(0,1)`$. With the internal proportions fixed, the two terms have respective degrees $`(1,1,1,3)`$ and $`(0,0,2,4)`$ in the four positive masses $`t_1,t_2,q,3\ell`$. Their sum is stationary under transfers between these masses. Its four derivatives are equal to $`V`$ by Euler's identity and total mass six. Hence

```math
t_1=t_2=1-z,\qquad q=1+z,\qquad 3\ell=3+z.
```

It follows that $`z\lt R\le g(z)`$, where

```math
g(z)=\left(\frac{1+z}{2}\right)^2\left(\frac{3+z}{4}\right)^4.
```

This polynomial is convex on $`[0,1]`$, with $`g(1/8)\lt1/8`$ and $`g(1)=1`$. Thus $`z\lt1/8`$. Since $`V>1\ge F`$, we obtain

```math
\frac{\Delta}{m}
\lt\frac{R}{Fm}=\frac{q\ell}{27 t_1t_2}D^3 B_\omega(a_1,\ldots,a_Q)
\le\frac{25}{441}D^3 A.
```

If $`A\ge7/4`$, the left side is at least $`(4-A)(A-1)^2/4\ge81/256`$, using monotonicity up to three. The right side is at most $`(25/441)(7/4)(5/4)^3\lt81/256`$ since $`A(3-A)^3`$ decreases on this range. Therefore $`A\lt7/4`$, giving the strict estimate

```math
\Delta\lt\frac{25}{252}mD^3\lt\frac1{10}mD^3 .
```

### Every cyclic weight is positive and comparable to the small mass

We adapt [Gu, Lemmas 4 and 5](https://zenodo.org/records/22667633) to a cycle with a small minimum. Write $`S=|\delta_A|+|\delta_B|`$. Since $`(4-A)/4\ge(1+D)/4\ge D/3`$ and likewise for $`B`$, weighted Cauchy–Schwarz gives

```math
\Delta\ge mDS^2/3+E.
```

Thus $`S\lt 11D/20`$. In particular $`D\le1+S`$ gives $`D\lt20/9`$, and $`A+B\ge2-S>7/9`$. Both $`h_A,h_B`$ lie in $`[D-S,3/2]`$, since $`h_A=(A+D-c)/2`$ and similarly for $`h_B`$.

Form the cyclic list $`x=(a_1/h_A,b_1/h_B,\ldots,a_n/h_A,b_n/h_B)`$. Its entries sum to more than $`1/2`$. Suppose its minimum is at most $`1/100`$. We claim that

```math
\sum_i x_i(1-x_{i+1})^2\ge2/9
```

with indices taken cyclically. If all entries are below $`1/3`$, this follows by bounding the squared factors below by $`4/9`$. Otherwise start at an entry at least $`1/3`$ and sum up to the first minimum, using Gu's inequality $`x(1-y)^2\ge f(x)-f(y)`$ for $`x,y\ge0`$, where $`f(x)=(1-\max(1-x,0)^2)/2`$. This gives at least $`5/18-1/100>2/9`$.

Each summand contributes to $`E`$ with a factor of at least $`m(D-S)^3`$. Consequently, writing $`w=S/D`$,

```math
\frac{\Delta}{mD^3}\ge\frac{w^2}{3}+\frac{2(1-w)^3}{9}
\ge\frac{13-5\sqrt5}{18}>\frac1{10}.
```

The minimum on $`[0,1]`$ occurs at $`(3-\sqrt5)/2`$. This contradiction shows that **each** $`a_i,b_i`$ exceeds $`9D/2000`$. In particular $`D=O(1/n)`$.

### A second use of the deficit

The first bound $`E/m\lt D^3/10`$ and the positive lower bound on the preceding cyclic weight imply $`|b_i-h_B|,|a_i-h_A|=O(D)`$ at every index. Since $`S=O(D)`$, all the cyclic weights are $`O(D)`$. Now only $`Q`$ of them occur in $`R`$, so

```math
B_\omega(a_1,\ldots,a_Q)\le\sum_{j=1}^Q a_j=O_Q(D),\qquad
\Delta/m=O_Q(D^4).
```

The completed squares, using $`4-A,4-B\ge1`$, give $`S=O_Q(D^2)`$. Dividing the improved energy bound by the preceding cyclic weight gives

```math
a_i,b_i=D+O_Q(D^{3/2}).
```

Summing the first list and using $`A=1+O_Q(D^2)`$ yields $`nD=1+O_Q(n^{-1/2})`$. Thus $`na_i,nb_i=1+O_Q(n^{-1/2})`$, as required for membership in $`K`$.

Finally $`z=O_Q(n^{-4})`$ by the formula for $`R`$, so $`q,\ell=1+O_Q(n^{-4})`$. Using $`F(1-\Delta)\le1`$, $`m\le1/4`$, and the Lipschitz bound for $`B_\omega`$ gives

```math
V\le1+\frac{B_\omega(\mathbf1)+O_Q(n^{-1/2})}{108 n^4}.
```

The equal-weight test supplies the matching lower bound.

## From cycles to an interval

Take $`n`$ large enough that all maximizers lie in the compact set cut out by $`(na_1,\ldots,na_Q)\in K`$. This set is common to all words. At each point of it, dependence on $`\omega`$ is through a nonnegative multiple of $`B_\omega(na_1,\ldots,na_Q)`$, by homogeneity. The multiplier is bounded independently of the word. The pointwise prefix comparisons therefore persist after maximization, as does uniform shrinking of the widths. In detail, the interval

```math
[V_n(p10^\infty), V_n(p48^\infty)]
```

is covered by the intervals for its one-digit extensions. The first child starts at the left endpoint, the last ends at the right endpoint, and consecutive children overlap. Repeatedly choose an extension whose interval contains a given target value. The infinite word so obtained has that value because the nested interval widths tend to zero. Hence the full interval with empty prefix lies in the closure of the finite $`L`$-values.

For consecutive $`n`$ these intervals eventually overlap. In fact, if $`B_-`$ and $`B_+`$ denote the two strict extremes at $`\mathbf1`$, the endpoints minus one, multiplied by $`108n^4`$, tend to $`B_-`$ and $`B_+`$ respectively. The same two limits hold for the next interval with **the same multiplier**, since $`n/(n+1)\to1`$. The intervals approach one from above, and one is itself realized by a single edge. Thus the closure contains $`[1,1+\varepsilon]`$ for some $`\varepsilon>0`$.

For every $`r>6`$ adjoin $`r-6`$ new vertices common to all edges. This preserves $`L`$ by AM–GM, with optimum at old total mass six and unit mass on each new vertex. By [Liu and Pikhurko, Theorem 2.1](https://arxiv.org/pdf/2605.25914#page=4), the closure of the finite normalized Lagrangians equals the set of ordinary family Turán densities. This proves the density assertion.

To see the non-jump conclusion directly, take $`\eta=\varepsilon/2`$. For any $`x`$ in the stated interval and any proposed jump size $`\delta>0`$, choose a finite graph with normalized Lagrangian $`\lambda`$ strictly between $`x`$ and $`x+\delta`$. Blow-ups with class proportions approaching optimal weights have densities tending to $`\lambda`$. In every induced subgraph on $`k`$ vertices the density is at most $`\lambda k^r/(k)_r`$, by using the induced class proportions in the Lagrangian. Here $`(k)_r=k(k-1)\cdots(k-r+1)`$. Choose $`k`$ sufficiently large that this upper bound is below $`x+\delta`$. Arbitrarily large blow-ups then exceed $`x`$ by at least $`(\lambda-x)/2`$ and avoid the required density on $`k`$ vertices. This rules out the jump. $`\square`$
