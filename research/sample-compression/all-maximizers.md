# A quadratic obstruction for every maximizing law

The [earlier price argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sample-compression/entropy-price.md) leaves open a favorable choice of maximizing law at intermediate probe prices. A change to the examples closes that gap. The result concerns the entropy method of [Huang and Lu, equation (3.1)](https://doi.org/10.5281/zenodo.25174014), used for the [sample compression problem](https://github.com/1337isnot1337/solved-conjectures/issues/2456). The general problem remains open.

## Statement

Use natural logarithms. On a finite domain $`S`$ take a finite binary class $`C`$ containing zero and use the whole domain labeled zero as sample. Write $`H\sim\mu`$ for a random row of the class. Set

```math
D=4096d\log(d+2),\qquad p(\mu)=\max_{x\in S}\Pr(H(x)=1),
```

```math
\Phi_\gamma(M,\mu)=\mathsf H(H|_M)-Dp(\mu)-\gamma|M|,
\qquad M\subseteq S,
```

where $`\mathsf H`$ denotes entropy and $`H|_M`$ is the trace. A trace on $`U`$ has a possible error at $`x`$ if some row with that trace has a one there. Write

```math
e_x(U,\mu)=\Pr_{H\sim\mu}\bigl(\exists h\in C:\ h|_U=H|_U,\ h(x)=1\bigr).
```

**Theorem.** There is an absolute $`c>0`$ such that for each sufficiently large $`d`$ and each $`\gamma\ge0`$, there exists a class of VC dimension exactly $`d`$ for which **every** global maximizer $`(M,\mu)`$ satisfies

```math
U\supseteq M,\qquad \max_{x\in S} e_x(U,\mu)<1/2
\quad\Longrightarrow\quad |U|\ge c d^2.
```

Thus price selection as a function of dimension and tie breaking among exact maximizing pairs cannot alone give a subquadratic bound if the law is kept fixed when enlarging the probes for a robust strict majority. The instance may depend on the price.

For $`\gamma\le4096/d`$ and for $`\gamma\ge\log(d+2)/(8192d)`$, the two outer cases of the [earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sample-compression/entropy-price.md) already work for all maximizers. In the first, a Hamming ball forces $`|M|\ge\Omega(d^2)`$ by comparison with its full trace. In the second, a singleton class with a marked cube forces an empty $`M`$ and the point mass on zero. It remains to treat

```math
4096/d\le\gamma\le \log(d+2)/(8192d). \tag{1}
```

## The class

Put $`L=1024`$, $`K=Ld`$, $`I=[K]^8`$, $`G=K^8`$, $`R=G/K`$, $`N=d^6`$ and $`b=\lceil\log d\rceil`$, where $`[n]=\{1,\ldots,n\}`$. Split $`I`$ into $`d`$ equal parts $`P_j`$, each of size $`LR`$.

An ordinary row is a triple $`(i,a,v)`$ with $`i\in I`$, $`a\in[N]\cup\{\bot\}`$ and $`v\in\{0,1\}^b`$. Its group $`j`$ is determined by $`i\in P_j`$. Its probes have the following labels.

- An index probe $`t_Q`$ for $`Q\subseteq I`$ of size at most $`R`$ indicates $`i\in Q`$.
- A label probe $`y_u`$ for $`u\in[N]`$ indicates $`a=u`$.
- A list probe $`z_{j,F}`$ for $`j\in[d]`$ and $`F\subseteq[N]`$ of size at most $`d^3`$ indicates that the row is in group $`j`$ and $`a\in F`$.
- An auxiliary probe $`x_{j,r}`$ for $`j\in[d]`$ and $`r\in[b]`$ gives $`v_r`$ in group $`j`$, and zero elsewhere.

Add the zero row. Also add all rows of a separate cube on $`d`$ new coordinates with a new marker that is one on the cube. All other entries on these rows are zero. The other rows have zeros on the new coordinates.

The cube gives VC dimension $`d`$ on the new coordinates. A shattered set cannot mix old and new coordinates. The restriction to the old coordinates has at most $`1+G(N+1)2^b`$ rows, which is polynomial in $`d`$. Thus the whole class has dimension exactly $`d`$ for large $`d`$.

The purpose of the auxiliary probes is that we can preserve all selected list observations, even after changing the labels $`a`$, by observing extra entries of $`v`$ in place of the lists. We first check that there are enough such entries.

## Size and probability bounds

Fix **any** globally maximizing pair $`(M,\mu)`$, which exists by finiteness and compactness. Write $`p=p(\mu)`$, $`w`$ for the ordinary mass, $`\nu`$ for the cube mass, and $`w_j`$ for the mass of group $`j`$. The marker gives $`\nu\le p`$. Index probes give $`w_j\le Lp`$, by partitioning the group into $`L`$ allowed sets, and $`p\ge w/K`$.

Take the $`8K`$ index probes testing each of the eight index positions against each possible value. The uniform law on ordinary indices with $`a=\bot`$ and $`v=0`$ has error $`1/K`$. This trial score gives

```math
\Phi_\gamma(M,\mu)\ge\log G-D/K-8K\gamma
\ge8\log K-5\log(d+2)\ge 3\log d . \tag{2}
```

By describing the row type and the row within the type, nonnegative score implies

```math
(D-d\log2)p+\gamma|M|\le
\log 3+\log G+\log(N+1)+b\log2.
```

The coefficient of $`\log d`$ on the right is $`14+\log 2`$. Consequently, for large $`d`$,

```math
p\le 1/(250d),\quad w_j\le 5/d,\quad |M|\le d^3/2. \tag{3}
```

Let $`Y=\{u:y_u\in M\}`$, $`m=|Y|`$, and let $`A`$ be the event that a selected label is positive. Write $`t_j=\Pr(A,\ \text{group }j)`$ and $`t=\sum_j t_j`$. The list probe $`z_{j,Y}`$ exists, so

```math
t_j\le p,\qquad t\le dp,\qquad t\le mp. \tag{4}
```

The vector of selected labels has entropy at most $`\log2+dp\log N`$. Given the row type and the ordinary index when present, each list or auxiliary probe of group $`j`$ contributes at most $`w_j\log2`$ to conditional entropy. This is less than $`\gamma`$ by (1) and (3). The cube contributes at most $`\nu d\log2`$. Thus

```math
\Phi_\gamma(M,\mu)\le
\log6+w\log G-(D-d\log2-d\log N)p
\le \log6+w\left(\log G-\frac{D-d\log2-d\log N}{K}\right).
```

The last parenthesis is $`(4+6/L)\log d+O(1)`$. Together with (2), for sufficiently large $`d`$ this gives

```math
w\ge 7/10,\qquad p\ge 7/(10K). \tag{5}
```

Let $`m_j`$ count all selected list and auxiliary probes for group $`j`$. Their joint entropy is at most $`h(w_j)+w_jm_j\log2`$, where $`h`$ is binary entropy. Indeed they vanish outside the group. Deleting them while keeping $`\mu`$ fixed saves $`\gamma m_j`$ and loses no more than this entropy. Hence

```math
m_j\le\frac{h(w_j)}{\gamma-w_j\log2}\le
\frac{(5/d)\log(ed/5)}{(4096-5\log 2)/d}<b. \tag{6}
```

Here $`h(u)\le u\log(e/u)`$, with the continuous interpretation at zero.

## A comparison that keeps all non-label observations

Let $`X`$ denote the original trace on $`M`$ with the $`y`$ probes removed. For each group replace its selected list and auxiliary probes by $`m_j`$ distinct auxiliary probes, possible by (6). On each ordinary row assign their bits to be the old answers in that group. Set the other auxiliary bits to zero. Keep the index and row type. The new non-label observations are then exactly $`X`$ up to renaming coordinates. Every new auxiliary marginal is at most $`p`$.

We use this change solely to build competitors to $`(M,\mu)`$. In particular we may now reassign $`a`$ on the ordinary rows, independently of what the old lists said. We may randomize the assignment on each old row. We set $`a=\bot`$ except on an event $`A'`$ of ordinary rows containing $`A`$, where we choose $`a`$ uniformly and independently among $`Y`$ and one fresh label. By (3) a fresh label exists. We select its probe as well. The following conditions suffice to keep every marginal at most $`p`$.

```math
\Pr(A',\ \text{group }j)\le p\ \text{for all }j,\qquad
\Pr(A')\le(m+1)p . \tag{7}
```

Indeed these bound every list and label probe, including the unselected ones. The other marginals were preserved or decreased. The cost increases by only one probe.

Write $`q(X)=\Pr(A\mid X)`$ and $`q'(X)=\Pr(A'\mid X)`$. The new label vector has conditional entropy $`\mathbb E h(q')+\Pr(A')\log(m+1)`$, while the old one has at most $`\mathbb E h(q)+t\log m`$ (take the last term as zero for $`m=0`$). Therefore if $`\Pr(A'\setminus A)=p`$, the trace entropy gain is at least

```math
\mathbb E[h(q')-h(q)]+p\log(m+1). \tag{8}
```

We now exploit maximality twice.

### Many labels are selected

Suppose $`m<\sqrt d`$. Then $`t\le mp\le 1/(250\sqrt d)`$. Discard groups with $`t_j>p/2`$, at most $`2\sqrt d`$ groups of total mass $`o(1)`$ by (3). In the remaining groups take the ordinary rows outside $`A`$ with $`q(X)\le d^{-1/3}`$. Their mass $`g`$ is at least $`0.6`$ for large $`d`$, by (5) and $`\Pr(q>d^{-1/3})\le d^{1/3}t`$.

Add each such row to $`A'`$ with probability $`p/g`$, starting from $`A`$. This adds mass $`p`$. The increment in any group is at most $`w_jp/g\le p/2`$, so (7) holds. Wherever $`q'`$ increases, $`q'\le d^{-1/3}+p/g\le2d^{-1/3}`$. Since $`h'(u)=\log((1-u)/u)`$, the entropy gain in (8) is at least

```math
p\bigl(\tfrac13\log d-O(1)\bigr)>\gamma
```

by (1) and (5). This contradicts maximality. Thus $`m\ge\sqrt d`$.

### Little unused probability in the groups

Let $`G_j`$ be the event of being in group $`j`$, outside $`A`$, with $`q(X)\le1/4`$. Write $`g_j=\Pr(G_j)`$. By (3)–(5) and Markov's inequality,

```math
\sum_j g_j\ge w-t-\Pr(q>1/4)\ge7/10-5dp\ge0.68 .
```

We claim

```math
\sum_j\min(p-t_j,g_j/4)<p. \tag{9}
```

Otherwise choose increments $`\lambda_j\in[0,\min(p-t_j,g_j/4)]`$ summing to $`p`$. Add each row in $`G_j`$ with probability $`\lambda_j/g_j`$ to $`A'`$ starting from $`A`$, skipping groups with $`g_j=0`$. This satisfies (7). At every $`X`$ where $`q`$ increases we have $`q\le q'\le 1/2`$. Thus the first term of (8) is nonnegative. The second is at least $`(p/2)\log d>\gamma`$ by (1) and (5), a contradiction. This proves (9).

## A common possible error after further probes

Return to the original law. Put $`J=\{j:p-t_j<g_j/4\}`$. Then (9) gives

```math
\sum_{j\notin J} g_j<4p,\qquad \sum_{j\in J}(p-t_j)<p.
```

Let $`U`$ be any set of at most $`d^2/10`$ probes. No containment assumption on $`M`$ is needed in this case. In group $`j`$ let $`n_j`$ count its list probes in $`U`$. On $`G_j`$, the probability mass with a positive answer on any label probe of $`U`$ is at most $`p-t_j`$. Indeed we can unite all those labels with $`Y`$ in a single list of size at most $`d^3`$, and $`G_j`$ excludes $`A`$. For any one list probe in $`U`$ of group $`j`$, split its list into at most two parts of size at most $`d^3-|Y|`$, by (3). Each part united with $`Y`$ is again an allowed list. The positive mass on $`G_j`$ for that probe is therefore at most $`2(p-t_j)`$.

On $`G_j`$ all probes for lists in other groups answer zero. Thus over $`j\in J`$ the mass in these events with some positive label or list answer on $`U`$ is at most

```math
\begin{aligned}
\sum_{j\in J}\min(w_j,(1+2n_j)(p-t_j))
&\le\sqrt{\frac5d\left(d+2|U|\right)p}\\
&\le \sqrt{\frac{1/d+1/5}{50}}<0.08
\end{aligned}
```

for large $`d`$, by Cauchy–Schwarz and (3).

Hence more than $`0.68-4p-0.08>1/2`$ of the mass is ordinary with zero answers to every label and list probe in $`U`$. Choose a single $`u`$ outside the union of all labels and lists used by $`U`$. This is possible since $`|U|(1+d^3)<N`$. For each row of that majority, change $`a`$ to $`u`$ while keeping the index and auxiliary bits. The trace on $`U`$ is unchanged and $`y_u`$ is now positive. This proves $`e_{y_u}(U,\mu)>1/2`$, completing the theorem. $`\square`$

The example itself admits linear compression. An index of a consistent concept needs only $`O(d)`$ bits, since there are $`2^d`$ cube rows and polynomially many other rows. The lower bound uses the particular objective, the law fixed during enlargement and the demand for robustness to every choice of representatives.
