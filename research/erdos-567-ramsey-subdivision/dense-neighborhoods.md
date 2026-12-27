# The neighborhood obstruction at prescribed polynomial degrees

Let $`F`$ be $`K_4`$ with one edge subdivided once. We extend the [neighborhood construction](https://github.com/1337isnot1337/solved-conjectures/blob/0747e1c95eb1cc799bec3f2a964878945030beb6/research/erdos-567-ramsey-subdivision/neighborhoods.md) to regular graphs of any prescribed degree exponent below one. We also bound the global independence number of these examples from both sides.

**Theorem.** Fix $`0<\theta<1`$ and an integer $`g\ge4`$. There is $`\epsilon>0`$ and there are arbitrarily large $`n`$ with a regular $`F`$-free graph $`G`$ of degree $`D=(1+o(1))n^\theta`$ on $`n`$ vertices such that

```math
 \alpha(G[N(v)])\le D n^{-\epsilon},\qquad
 \operatorname{girth}(G[N(v)])>g
 \quad\text{for every }v .
```

For a fixed integer $`C>2`$ depending on $`\theta`$, these examples have $`n=m^C`$ and satisfy

```math
 \frac nm\le\alpha(G)\le\left(1+\frac1m\right)\frac nm,
 \qquad
 e_G(X)\ge\frac{D|X|^2}{8n}\quad\text{whenever } |X|\ge2n/m .
```

Here $`e_G(X)`$ counts edges with both ends in $`X`$. In particular every subset of size at least $`2n/m`$ has a vertex of induced degree at least $`D|X|/(4n)`$. If $`|X|\ge n^{1-\epsilon/2}`$ as well, every independent set inside that vertex's induced neighborhood has size at most $`4n^{-\epsilon/2}`$ times this degree. Thus one cannot generally get a large independent set by taking a large induced subgraph first and then searching a maximum-degree neighborhood, even in regular graphs of high degree.

The lower bound $`\alpha(G)\ge n/m`$ is much larger than $`\sqrt n`$. These examples do not give a clique counterexample to [Erdős 567(iii)](https://github.com/1337isnot1337/solved-conjectures/issues/1390).

## A system of lines

We use the sphere idea of [Behrend](https://doi.org/10.1073/pnas.32.12.331) and the arithmetic construction of [Ruzsa and Szemerédi](https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec06-09.pdf#page=15). We give the quantitative details because the number of positions on a line grows here.

Fix an integer $`j\ge8`$. For each sufficiently large $`m`$, put

```math
 B=m^{j+1},\qquad M=mB^j,\qquad
 C=j^2+j+2,\qquad \sigma=j^2-2j-1 .
```

Use the $`n=mM=m^C`$ vertices $`(i,x)`$ with $`0\le i<m`$ and $`x\in\mathbb Z/M\mathbb Z`$. For any integer $`1\le t\le m^\sigma`$ we can select a set $`T`$ of $`t`$ slopes such that the lines

```math
 \{(i,b+is):0\le i<m\},
 \qquad s\in T,\quad b\in\mathbb Z/M\mathbb Z
```

have the following properties.

* Every vertex lies on one line for each slope.
* A pair of distinct vertices lies on at most one line.
* Making each line a clique produces a graph in which every triangle lies on a single line.

Take slopes with $`j`$ base-$`B`$ digits, each digit in $`[0,m^j-1]`$. Among the $`m^{j^2}`$ digit vectors there are at most $`jm^{2j}+1`$ squared norms. Some norm occurs at least $`m^\sigma`$ times for large $`m`$. Choose $`t`$ of these slopes.

If two lines share points in positions $`i<k`$, then $`(k-i)(s-s')=0`$ modulo $`M`$. The absolute value on the left is below $`mB^j`$, so the slopes agree and the common point fixes the intercept. For a triangle on positions $`i<k<l`$ the successive slopes $`s,s'`$ and the long slope $`s''`$ satisfy

```math
 (k-i)s+(l-k)s'=(l-i)s''\pmod M.
```

Both sides lie in $`[0,M)`$, and neither base-$`B`$ calculation has a carry since $`(l-i)(m^j-1)<B`$. Hence the third vector is a strict convex combination of the first two. Equal Euclidean norms force all three to be equal. This proves the line properties.

## Putting a graph on each line

Let $`J`$ be any $`F`$-free graph on $`m`$ vertices. Put one copy of $`J`$ on each line, using any bijection, and take the union of their edges. The graph is $`F`$-free. Indeed the two triangles of a diamond share an edge and so must be on the same line. The two pages are consequently adjacent in the graph of **completed** lines. Any additional common neighbor forms a triangle with them in that graph, so also belongs to their line. Each of the seven edges would therefore come from this one copy of $`J`$.

At a vertex $`v`$ the graph on its neighbors is exactly the disjoint union of the $`t`$ neighborhood graphs there in the respective copies. An edge between different parts would form a triangle through $`v`$ on two lines. Consequently lower bounds on neighborhood girth and upper bounds on neighborhood independence ratios pass unchanged to the new graph.

To obtain a regular starting graph, take a graph from the [first theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0747e1c95eb1cc799bec3f2a964878945030beb6/research/erdos-567-ramsey-subdivision/neighborhoods.md) as $`J`$. Use $`j=8`$ and $`t=m`$, index the slopes by $`0,\ldots,m-1`$, and label position $`i`$ on a line of index $`u`$ by vertex $`i+u`$ modulo $`m`$ of $`J`$. Every vertex now has degree $`\sum_{z\in V(J)}d_J(z)=2e(J)`$. The order is $`m^{74}`$, so a bound $`m^{-\epsilon_0}`$ for the local independence ratio is still a negative power of the new order.

## The final degree and the global independent sets

Use one of these regular starting graphs as the new $`J`$, writing $`m`$ for its order and $`d\ge1`$ for its degree. Choose $`j`$ so large that $`5<C\theta<\sigma`$. Then

```math
 t=\lfloor n^\theta/d\rfloor,\qquad
 t/m^4\longrightarrow\infty,\qquad
 1\le t\le m^\sigma,
```

since $`d\le m`$. Now every choice of bijections gives regular degree $`D=td=(1+o(1))n^\theta`$. The neighborhood conditions follow as above, with the exponent on $`m`$ divided by $`C`$.

Choose the bijections independently uniformly on the lines. Fix a set $`X`$ of $`x`$ vertices and let $`x_L`$ denote the number on line $`L`$. The $`tM`$ line counts sum to $`tx`$, so

```math
 \mu:=\mathbb E e_G(X)
 =\frac{d}{m-1}\sum_L\binom{x_L}{2}
 \ge\frac{tdx}{2(m-1)}(x/M-1).
```

The line contributions to $`e_G(X)`$ are independent and lie between zero and $`md/2`$. For $`x\ge(1+1/m)M`$, the probability of falling below $`\mu/2`$ is at most

```math
 \exp(-c\mu/(md))\le \exp(-c' t n/m^4)
```

by the Chernoff bound for independent variables rescaled to $`[0,1]`$, with absolute positive constants $`c,c'`$. Indeed $`x(x/M-1)\ge n/m^2`$. Thus with positive probability $`e_G(X)\ge\mu/2`$ for every such $`X`$, by summing over at most $`2^n`$ subsets. This rules out independent sets of that size. If $`x\ge2M`$, substitution gives the stated lower bound on the edges.

All vertices of any one fixed position $`i`$ form an independent set of size $`M`$. More generally, in any union of copies of $`J`$ on lines with the three properties above, the lines through a fixed point give an independent set of size at least $`t(\alpha(J)-1)`$. Choose an independent set on each of these lines, excluding the fixed point. Even in the completed graph there is no edge between the selected portions of different lines. This explains a limitation of trying to derive a global Ramsey counterexample from a construction with small neighborhood independence ratios.
