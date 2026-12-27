# A 3-chromatic graph whose polynomial removal threshold lies strictly between 1/5 and 1/3

## 1. Statement

For a graph $`H`$ let $`\delta_{\mathrm{poly}}(H)`$ be its polynomial removal threshold: the infimum of all $`\gamma`$ such that every $`n`$-vertex graph with minimum degree at least $`\gamma n`$ and with $`\varepsilon n^2`$ edge-disjoint copies of $`H`$ contains at least $`\mu\varepsilon^{1/\mu}n^{v(H)}`$ copies of $`H`$, for some $`\mu=\mu(\gamma)>0`$ and all $`\varepsilon>0`$.

Let $`H_8`$ be the graph with vertices $`0,1,\dots,7`$ and the ten edges

```math
01,\ 12,\ 23,\ 34,\ 45,\ 56,\ 67,\ 70,\quad 04,\quad 26 .
```

It is 3-chromatic: the cycle $`0,1,2,3,4`$ is odd, and the colouring $`0,2\mapsto a`$, $`4,6\mapsto b`$, $`1,3,5,7\mapsto c`$ is proper.

**Theorem 1.** There is a constant $`c>0`$ such that

```math
\tfrac14\ \le\ \delta_{\mathrm{poly}}(H_8)\ \le\ \tfrac13-c .
```

[Gishboliner, Jin and Sudakov](https://arxiv.org/pdf/2301.13789#page=12) asked in Section 6 of their paper whether some graph $`H`$ satisfies $`\frac15<\delta_{\mathrm{poly}}(H)<\frac13`$. [Problem 5.5 of the survey by Huang and Liu](https://arxiv.org/pdf/2610.39759#page=19) asks whether $`\delta_{\mathrm{poly}}`$ takes values other than $`\frac1{2k-1}`$, $`k\ge2`$, on 3-chromatic graphs. Theorem 1 answers both questions with yes.

The upper bound comes from a structural statement. A graph is *$`C_5`$-colourable* if it has a homomorphism to the 5-cycle.

**Theorem 2.** There is a constant $`c>0`$ such that every graph $`G`$ with $`\delta(G)\ge(\frac13-c)|V(G)|`$ and without a homomorphism $`H_8\to G`$ is $`C_5`$-colourable.

*Theorem 2 implies the upper bound.* Let $`\mathcal I_H`$ be the set of minimal graphs $`H'`$ with $`H\to H'`$, so a graph is $`\mathcal I_H`$-free exactly if $`H`$ has no homomorphism to it. [Theorem 1.4 of Gishboliner, Jin and Sudakov](https://arxiv.org/pdf/2301.13789#page=2) says $`\delta_{\mathrm{poly}}(H)\le\delta_{\hom}(\mathcal I_H)`$, where $`\delta_{\hom}(\mathcal I_H)`$ is the infimum of the $`\gamma`$ for which one $`\mathcal I_H`$-free graph $`F`$ receives a homomorphism from every $`\mathcal I_H`$-free graph $`G`$ with $`\delta(G)\ge\gamma|V(G)|`$. By Theorem 2 the graph $`F=C_5`$ works for $`\gamma=\frac13-c`$. It is $`\mathcal I_{H_8}`$-free, by Lemma 3 below: in $`C_5`$ two vertices have a common neighbour exactly if they are equal or not adjacent, so for edges $`ab`$ and $`cd`$ of $`C_5`$ the condition of Lemma 3 says that no vertex of $`\{a,b\}`$ is adjacent to a vertex of $`\{c,d\}`$. But if the two edges share a vertex, say $`a=c`$, then $`b`$ is adjacent to $`c`$, and two disjoint edges of $`C_5`$ are joined by an edge. $`\square`$

## 2. Linked and apart

All graphs are finite and simple, $`N(x)`$ is the neighbourhood of $`x`$. Two vertices $`x,y`$ (possibly equal) of a graph without isolated vertices are *linked* if they have a common neighbour, and *apart* otherwise. We write $`x\,R\,y`$ for linked and $`x\,D\,y`$ for apart. A vertex is linked with itself. In a triangle-free graph adjacent vertices are apart.

**Lemma 3.** There is a homomorphism $`H_8\to G`$ if and only if $`G`$ has edges $`ab`$ and $`cd`$ (they may share vertices or be equal) such that each of $`a,b`$ is linked with each of $`c,d`$.

*Proof.* The vertices $`0,4`$ and $`2,6`$ of $`H_8`$ form two edges, and the other four vertices $`1,3,5,7`$ have the neighbourhoods $`\{0,2\}`$, $`\{2,4\}`$, $`\{4,6\}`$, $`\{6,0\}`$. So a homomorphism consists of the images $`a,b`$ of $`0,4`$, the images $`c,d`$ of $`2,6`$, and one common neighbour for each of the four pairs. $`\square`$

We call $`G`$ *good* if there is no homomorphism $`H_8\to G`$. A good graph is triangle-free, because $`H_8`$ is 3-colourable. We use Lemma 3 in this form.

> **(E)** Let $`G`$ be good and let $`ab`$, $`cd`$ be edges. If three of the pairs $`ac,ad,bc,bd`$ are linked, then the fourth pair is apart.

The notation "(E) for $`(a,b)`$ and $`(c,d)`$" means that we apply this rule to the edges $`ab`$ and $`cd`$.

## 3. The lower bound

Let $`U`$ be the graph with the four vertices $`A_1,B_1,A_2,B_2`$ and the two edges $`A_1B_1`$, $`A_2B_2`$. Let $`P`$ be the graph on the 12 vertices $`0,\dots,7,A_1,B_1,A_2,B_2`$ whose edges are those of $`H_8`$, those of $`U`$, and

```math
0A_1,\ 1B_1,\ 2A_2,\ 3B_2,\ 4B_1,\ 5A_1,\ 6B_2,\ 7A_2 .
```

**Lemma 4.** Every homomorphism $`H_8\to P`$ maps the vertex set of $`H_8`$ bijectively to $`\{0,\dots,7\}`$.

*Proof.* The neighbourhoods in $`P`$, and the vertices linked with a given vertex (apart from the vertex itself), are as follows.

| vertex | neighbours | linked with |
|---|---|---|
| 0 | 1, 4, 7, A1 | 2, 3, 5, 6, A2, B1 |
| 1 | 0, 2, B1 | 3, 4, 6, 7, A1, A2 |
| 2 | 1, 3, 6, A2 | 0, 4, 5, 7, B1, B2 |
| 3 | 2, 4, B2 | 0, 1, 5, 6, A2, B1 |
| 4 | 0, 3, 5, B1 | 1, 2, 6, 7, A1, B2 |
| 5 | 4, 6, A1 | 0, 2, 3, 7, B1, B2 |
| 6 | 2, 5, 7, B2 | 0, 1, 3, 4, A1, A2 |
| 7 | 0, 6, A2 | 1, 2, 4, 5, A1, B2 |
| A1 | 0, 5, B1 | 1, 4, 6, 7 |
| B1 | 1, 4, A1 | 0, 2, 3, 5 |
| A2 | 2, 7, B2 | 0, 1, 3, 6 |
| B2 | 3, 6, A2 | 2, 4, 5, 7 |

No edge of $`P`$ joins two linked vertices, so $`P`$ is triangle-free. The map $`i\mapsto i+2`$ (modulo 8), $`A_1\mapsto A_2\mapsto B_1\mapsto B_2\mapsto A_1`$ is an automorphism of $`P`$. Up to its powers there are six kinds of edges $`xy`$. For each we list the set $`L`$ of vertices linked with both $`x`$ and $`y`$; since $`x`$ and $`y`$ are apart, $`x,y\notin L`$.

| edge | $`L`$ | edges of $`P`$ inside $`L`$ |
|---|---|---|
| 0 1 | 3, 6, A2 | none |
| 1 2 | 4, 7 | none |
| 0 4 | 2, 6 | 2 6 |
| 0 A1 | 6 | none |
| 1 B1 | 3 | none |
| A1 B1 | empty | none |

By Lemma 3 the two edges used by a homomorphism $`H_8\to P`$ are $`04`$ and $`26`$, in some order. The common neighbours are unique: $`0,2`$ have only $`1`$; $`0,6`$ only $`7`$; $`4,2`$ only $`3`$; $`4,6`$ only $`5`$. So the image is $`\{0,\dots,7\}`$. $`\square`$

**Proposition 5.** $`\delta_{\mathrm{poly}}(H_8)\ge\frac14`$.

*Proof.* Fix $`0<\alpha<1`$. By a construction of Behrend type (N. Alon, *Testing subgraphs in large graphs*, Random Structures & Algorithms 21 (2002), Lemma 3.1) there is, for every $`M`$, a set $`S\subseteq\{1,\dots,M\}`$ with $`|S|\ge M e^{-10\sqrt{\log 4\,\log M}}`$ in which $`s_1+s_2+s_3+s_4=4s_5`$ has only solutions with all $`s_i`$ equal. Let $`W_0,\dots,W_7`$ be copies of $`\{1,\dots,8M\}`$. For $`1\le x\le M`$ and $`s\in S`$ take the copy $`K_{x,s}`$ of $`H_8`$ in which vertex $`i`$ is the element $`x+is`$ of $`W_i`$, and let $`J`$ be the union of these copies. Two different copies $`K_{x,s}`$ share no edge, because $`x+is`$ and $`x+js`$ with $`i\neq j`$ determine $`s`$ and $`x`$. A copy of $`H_8`$ in $`J`$ with vertex $`i`$ in $`W_i`$ for all $`i`$ contains a cycle through $`W_0,W_1,W_2,W_3,W_4`$, whose edges come from copies with parameters $`s_1,s_2,s_3,s_4`$ (along the path) and $`s_5`$ (for the edge $`04`$). Then $`s_1+s_2+s_3+s_4=4s_5`$, so all are equal, and the five vertices lie in one $`K_{x,s}`$. There are at most $`M|S|\le M^2`$ such 5-cycles, hence at most $`M^2(8M)^3`$ such copies of $`H_8`$.

Replace every vertex of $`J`$ by $`t`$ independent vertices, edges by complete bipartite graphs. Every $`K_{x,s}`$ becomes a blow-up of $`H_8`$, which contains $`t^2`$ edge-disjoint copies of $`H_8`$ with vertex $`i`$ in part $`i`$ if $`t`$ is a prime larger than 8 (take the vertices $`a+ib`$ modulo $`t`$ in part $`i`$, for $`a,b`$ modulo $`t`$). We get parts $`V_0,\dots,V_7`$ of size $`8Mt`$ each, with at least $`M|S|t^2`$ edge-disjoint copies of $`H_8`$, and at most $`8^3M^5t^8`$ copies of $`H_8`$ with vertex $`i`$ in $`V_i`$.

Add the four sets $`A_1,B_1,A_2,B_2`$, each of the same size $`u`$, and join two sets completely if the corresponding vertices are adjacent in $`P`$ and at least one of them is one of the four new sets. Choose $`u`$ such that $`64Mt/n\to\alpha`$ for $`t\to\infty`$, where $`n=64Mt+4u`$. Every vertex is joined completely to at least one new set, so the minimum degree is at least $`u=(1-\alpha-o(1))\frac n4`$. The graph has a homomorphism to $`P`$, so by Lemma 4 every copy of $`H_8`$ uses one vertex of each $`V_i`$, and it is one of the copies counted above up to one of the automorphisms of $`H_8`$. Let $`\varepsilon n^2`$ be the number of our edge-disjoint copies. Then

```math
\varepsilon\ \ge\ c_\alpha\,\frac{|S|}{M}\ \ge\ c_\alpha\, e^{-10\sqrt{\log4\,\log M}},\qquad
\frac{\#\{\text{copies of }H_8\}}{n^8}\ \le\ C_\alpha M^{-3}
```

with positive constants depending only on $`\alpha`$. If the number of copies were at least $`\mu\varepsilon^{1/\mu}n^8`$ for a fixed $`\mu>0`$, then $`C_\alpha M^{-3}\ge\mu\,(c_\alpha e^{-10\sqrt{\log4\,\log M}})^{1/\mu}`$ for all $`M`$, which is false for large $`M`$. Hence $`\delta_{\mathrm{poly}}(H_8)\ge\frac{1-\alpha}4`$ for every $`\alpha>0`$. $`\square`$

## 4. Conventions for the proof of Theorem 2

Suppose that Theorem 2 is false. Then for every $`k`$ there is a good graph $`G_k`$ with minimum degree at least $`(\frac13-\frac1k)|V(G_k)|`$ that is not $`C_5`$-colourable. We work with this sequence and lead it to a contradiction. The index $`k`$ is not written.

* For $`A\subseteq V=V(G_k)`$ let $`|A|`$ denote the number of elements of $`A`$ divided by $`|V|`$. So $`|V|=1`$ and $`|N(x)|\ge\frac13-o(1)`$ for every vertex $`x`$.
* We pass to subsequences whenever useful, also inside a proof by contradiction, so that the measures of the finitely many sets under discussion converge. A set is *null* if its measure tends to 0, and *substantial* if its measure tends to a positive limit. Equations and inequalities between measures are meant in the limit.
* $`A\subseteq^*B`$ means that $`A\setminus B`$ is null, $`A\approx B`$ means $`A\subseteq^*B`$ and $`B\subseteq^*A`$. "Almost all $`x\in A`$" means all $`x\in A`$ outside a null set. If we say $`N(x)\subseteq^*B`$ for all, or almost all, $`x\in A`$, we mean it with one common error bound that tends to 0.
* $`A`$ is *almost complete* to $`B`$ if $`N(x)\supseteq^*B`$ for almost all $`x\in A`$. By double counting this is symmetric in $`A`$ and $`B`$. In the same way, if $`N(x)\cap B`$ is null for almost all $`x\in A`$, then $`N(y)\cap A`$ is null for almost all $`y\in B`$.
* If a statement about all vertices, or all 5-cycles, of $`G_k`$ fails for infinitely many $`k`$, we may choose counterexamples and pass to that subsequence. So if every such choice leads to a contradiction, then the statement holds for all large $`k`$.

Two facts are used all the time.

> **(P)** If $`x,y,z`$ are pairwise apart, then $`V\approx N(x)\cup N(y)\cup N(z)`$, the three sets are disjoint, and each of the three neighbourhoods has measure $`\frac13`$.

> **(T)** Adjacent vertices are apart. So $`N(x)\cap N(y)=\emptyset`$ for every edge $`xy`$; in particular no neighbour of $`x`$ is adjacent to a neighbour of $`x`$.

$`G_k`$ is not bipartite, since bipartite graphs are $`C_5`$-colourable. Let $`C`$ be a shortest odd cycle. It has length at least 5, and then no vertex has more than two neighbours on $`C`$ (otherwise there is a shorter odd cycle). So $`|C|(\frac13-\frac1k)\le2`$, which gives $`|C|<7`$ for large $`k`$. Hence $`G_k`$ contains 5-cycles.

For a 5-cycle $`C=(c_0,c_1,c_2,c_3,c_4)`$, indices modulo 5, and a vertex $`v`$ we write

```math
T_i=N(c_i),\qquad D_C(v)=\{\,i:\ v\,D\,c_i\,\},
```

and $`D(v)`$ if $`C`$ is clear. Note $`c_i\,R\,c_{i\pm2}`$ and $`T_i\cap T_{i\pm1}=\emptyset`$. A vertex $`x\in T_i`$ is apart from $`c_i`$ and linked with $`c_{i-1}`$ and $`c_{i+1}`$, so

```math
x\in T_i\ \Rightarrow\ i\in D(x)\subseteq\{i,i+2,i+3\}. \tag{1}
```

If $`x\in N(v)`$ and $`v`$ is linked with $`c_i`$ and $`c_{i+1}`$, then (E) for $`(v,x)`$ and $`(c_i,c_{i+1})`$ gives

```math
v\,R\,c_i,\ v\,R\,c_{i+1},\ x\in N(v)\ \Rightarrow\ D(x)\cap\{i,i+1\}\ne\emptyset. \tag{2}
```

## 5. The first main lemma

**Lemma 6.** For all large $`k`$, every 5-cycle $`C`$ and every vertex $`v`$ there is an index $`i`$ with $`\{i-1,i+1\}\subseteq D_C(v)`$.

A subset of $`\mathbb Z_5`$ without two elements at distance 2 is empty, a single element, or a pair of neighbours. So, up to a rotation, we have to exclude $`D(v)=\{0,1\}`$, $`D(v)=\emptyset`$ and $`D(v)=\{0\}`$. Let $`X=N(v)`$.

### 5.1. $`D(v)=\{0,1\}`$

Here $`v,c_0,c_1`$ are pairwise apart. With $`P=T_0`$ and $`Q=T_1`$, (P) gives the partition $`V\approx X\cup P\cup Q`$ into sets of measure $`\frac13`$. The vertex $`v`$ is linked with $`c_2,c_3,c_4`$. Choose $`u_2\in X\cap T_2`$ and $`u_3\in X\cap T_3`$.

(a) (E) for $`(c_3,u_3)`$ and $`(c_0,c_1)`$: $`c_3`$ is linked with $`c_0`$ and $`c_1`$, so $`u_3`$ is apart from $`c_0`$ or from $`c_1`$. The reflection $`i\mapsto1-i`$ exchanges the two cases, so let $`u_3\,D\,c_0`$. As $`u_3\,D\,v`$, the set $`N(u_3)`$ is disjoint from $`X\cup P`$, so $`N(u_3)\approx Q`$.

(b) Let $`x\in X\cap T_2`$ and $`q\in Q\cap N(u_3)`$. (E) for $`(c_2,x)`$ and $`(u_3,q)`$: $`c_2\,R\,u_3`$ by $`c_3`$, $`c_2\,R\,q`$ by $`c_1`$, $`x\,R\,u_3`$ by $`v`$. So $`x\,D\,q`$.

(c) Let $`q\in Q\cap N(u_3)`$. (E) for $`(c_1,q)`$ and $`(c_3,c_4)`$: $`c_1\,R\,c_3`$, $`c_1\,R\,c_4`$, and $`q\,R\,c_3`$ by $`u_3`$. So $`q\,D\,c_4`$.

(d) Let $`x\in X\cap T_2`$. By (1) and (2) for $`\{3,4\}`$, $`x\,D\,c_4`$. Let $`x\in X\cap T_4`$. By (1) and (2) for $`\{2,3\}`$, $`x\,D\,c_2`$.

Let $`\beta=|Q\cap T_4|`$. Since $`T_4\cap P=\emptyset`$, we have $`|X\cap T_4|\ge\frac13-\beta`$, so $`|X\setminus T_4|\le\beta`$.

(e) *For every $`x\in X\cap T_2`$ we have $`|N(x)\cap P|=\beta`$ and $`|N(x)\cap Q|=\frac13-\beta`$. Moreover $`|X\cap T_4|=\frac13-\beta`$, and almost all $`q\in Q`$ satisfy $`N(q)\cap X\cap T_4=\emptyset`$.* Indeed $`N(x)\cap X=\emptyset`$, and $`N(x)\cap T_4=\emptyset`$ by (d), so $`|N(x)\cap Q|\le\frac13-\beta`$. Almost all $`q\in Q`$ lie in $`N(u_3)`$. For such $`q`$ the set $`N(q)`$ is disjoint from $`Q`$ (as $`q\in T_1`$), from $`T_4`$ by (c), and from $`N(x)`$ by (b). So $`\frac13\le|N(q)|\le|X\setminus T_4|+|P\setminus N(x)|\le\beta+\frac13-|N(x)\cap P|`$, which gives $`|N(x)\cap P|\le\beta`$. As $`|N(x)|\ge\frac13`$, equality holds everywhere.

Suppose $`\beta<\frac13`$. Then $`X\cap T_4`$ is substantial, and by (e) and double counting almost all $`x\in X\cap T_4`$ have null $`N(x)\cap Q`$, hence $`N(x)\approx P`$. By (d), $`N(x)\cap T_2=\emptyset`$, so $`T_2\cap P`$ is null. Since $`T_2\cap Q=\emptyset`$, we get $`T_2\approx X`$. So almost all $`x\in X\cap T_4`$ lie in $`X\cap T_2`$, and (e) gives $`|N(x)\cap P|=\beta<\frac13`$, a contradiction to $`N(x)\approx P`$.

So $`\beta=\frac13`$. Then $`T_4\approx Q`$ and $`X\cap T_4`$ is null. By (e) for $`x=u_2`$, $`N(u_2)\approx P`$, and for almost all $`q\in Q`$ the set $`N(q)`$ is, up to a null set, contained in $`X\cup(P\setminus N(u_2))\approx X`$. So $`Q`$ is almost complete to $`X`$, and almost all $`x\in X`$ have neighbours in $`T_4\approx Q`$. By (d) this is impossible for $`x\in X\cap T_2`$, so $`X\cap T_2`$ is null. As $`T_2\cap Q=\emptyset`$, we get $`T_2\approx P`$. But $`u_2\in T_2`$ is adjacent to $`c_2`$, so $`N(u_2)\cap T_2=\emptyset`$, a contradiction to $`N(u_2)\approx P`$.

### 5.2. $`D(v)=\emptyset`$

For every $`j`$ choose $`x_j\in X\cap T_j`$. By (2), $`D(x_j)`$ meets every pair $`\{i,i+1\}`$. With (1) this gives $`D(x_j)=\{j,j+2,j+3\}`$. So $`x_j,c_{j+2},c_{j+3}`$ are pairwise apart, and by (P) all $`T_i`$ have measure $`\frac13`$ and $`N(x_j)\approx V\setminus(T_{j+2}\cup T_{j+3})`$. As $`N(x_j)\cap T_j=\emptyset`$,

```math
T_j\subseteq^*T_{j+2}\cup T_{j+3}\qquad\text{for all }j .
```

So almost every vertex that lies in some $`T_j`$ lies in exactly two of these sets, $`T_{i-1}`$ and $`T_{i+1}`$ for some $`i`$ (three of the $`T_j`$ always include two consecutive ones, which are disjoint). Let $`Y_i=T_{i-1}\cap T_{i+1}`$ and $`E=V\setminus\bigcup_iT_i`$. Then $`|Y_{j-1}|+|Y_{j+1}|=|T_j|=\frac13`$ for all $`j`$, so $`|Y_i|=\frac16`$ for all $`i`$, and $`|E|=\frac16`$. Moreover $`N(x_j)\approx Y_j\cup E`$. So there is a vertex $`e\in E`$ adjacent to $`x_0,\dots,x_4`$. It is linked with all $`c_j`$. By (2), applied to $`e`$ instead of $`v`$, every $`w\in N(e)`$ satisfies $`D(w)\cap\{i,i+1\}\neq\emptyset`$ for all $`i`$. But $`w\in Y_j`$ is adjacent to $`c_{j-1}`$ and $`c_{j+1}`$, so it is linked with $`c_{j-2}`$ and $`c_{j+2}`$, and $`\{j+2,j-2\}`$ is a pair of consecutive indices. So $`N(e)`$ is disjoint from all $`Y_j`$, hence $`N(e)\subseteq^*E`$ and $`|N(e)|\le\frac16`$, a contradiction.

### 5.3. $`D(v)=\{0\}`$

Now $`v`$ is linked with $`c_1,c_2,c_3,c_4`$, and $`X\cap T_0=\emptyset`$. By (1) and (2), for $`x\in X`$,

```math
x\in T_1\Rightarrow1,3\in D(x),\quad x\in T_2\Rightarrow2,4\in D(x),\quad x\in T_3\Rightarrow3,1\in D(x),\quad x\in T_4\Rightarrow4,2\in D(x). \tag{3}
```

For $`x\in X\cap T_1`$ and $`y\in X\cap T_4`$, (E) for $`(c_1,x)`$ and $`(c_4,y)`$ applies: $`c_1\,R\,c_4`$ by $`c_0`$ and $`x\,R\,y`$ by $`v`$. So $`x\,D\,c_4`$ or $`y\,D\,c_1`$. Hence all $`y\in X\cap T_4`$ are apart from $`c_1`$, or all $`x\in X\cap T_1`$ are apart from $`c_4`$. The reflection $`i\mapsto-i`$ exchanges these cases, so we assume the first one:

```math
\text{every }y\in X\cap T_4\text{ has }1,2,4\in D(y). \tag{4}
```

By (1), $`X\cap T_4`$ is then disjoint from $`T_1`$ (whose elements are linked with $`c_2`$) and from $`T_2`$ (whose elements are linked with $`c_1`$).

*Structure.* Fix $`u_4\in X\cap T_4`$ and let $`W=N(u_4)`$. By (P), $`V\approx T_1\cup T_2\cup W`$ is a partition into sets of measure $`\frac13`$, and $`W\cap T_4=\emptyset`$, $`W\cap X=\emptyset`$. So $`X\cup T_4\subseteq^*T_1\cup T_2`$. The set $`X\cap T_4`$ is disjoint from $`T_1\cup T_2`$, hence null. By measure,

```math
X\cup T_4\approx T_1\cup T_2,\qquad |T_4|=\tfrac13 .
```

$`T_0`$ is disjoint from $`X`$ and from $`T_4`$, so $`T_0\approx W`$.

*There is $`u_1\in X\cap T_1`$ linked with $`c_4`$.* Otherwise all $`x\in X\cap T_1`$ are apart from $`c_4`$, and the reflected argument gives that $`X\cap T_1`$ is null and $`X\cup T_1\approx T_4\cup T_3`$. Since also $`X\cap T_4`$ is null, the first structure gives $`X\subseteq^*T_2`$ and the second gives $`X\subseteq^*T_3`$, but $`T_2\cap T_3=\emptyset`$. Fix such a $`u_1`$, and fix $`u_2\in X\cap T_2`$.

*Four consequences.* $`N(u_2)`$ is disjoint from $`X`$ and, by (3), from $`T_4`$. So $`N(u_2)\approx W`$.

(a) For $`x\in X\cap T_1`$ and $`w\in T_0\cap N(u_2)`$, hence for almost all $`w\in W`$: $`x\,D\,w`$. This is (E) for $`(c_1,x)`$ and $`(u_2,w)`$: $`c_1\,R\,u_2`$ by $`c_2`$, $`c_1\,R\,w`$ by $`c_0`$, $`x\,R\,u_2`$ by $`v`$.

(b) For $`z\in T_2\cap T_4`$ and $`w\in T_0\cap N(u_2)`$, hence for almost all $`w\in W`$: $`z\,D\,w`$. This is (E) for $`(c_2,z)`$ and $`(c_0,w)`$: $`c_2\,R\,c_0`$ by $`c_1`$, $`c_2\,R\,w`$ by $`u_2`$, $`z\,R\,c_0`$ by $`c_4`$.

(c) For $`z\in T_2\cap T_4`$: $`u_1\,D\,z`$. This is (E) for $`(c_1,u_1)`$ and $`(c_4,z)`$: $`c_1\,R\,c_4`$ by $`c_0`$, $`c_1\,R\,z`$ by $`c_2`$, $`u_1\,R\,c_4`$ by choice.

(d) For $`x\in X\cap T_1`$ and $`z\in T_2\cap N(u_1)`$: $`x\,D\,z`$. This is (E) for $`(v,x)`$ and $`(c_2,z)`$: $`v\,R\,c_2`$, $`v\,R\,z`$ by $`u_1`$, $`x\,R\,c_2`$ by $`c_1`$.

*Measures.* Let $`r=|T_1\cap T_4|`$ and $`\Gamma=T_2\cap T_4`$. Then $`|\Gamma|=\frac13-r`$ and $`X\cap T_1\approx T_1\setminus T_4`$ has measure $`\frac13-r`$. The set $`N(u_1)`$ is disjoint from $`X`$, from $`T_1`$ and, by (3), from $`T_3`$. So $`N(u_1)\subseteq^*\Gamma\cup(W\setminus T_3)`$ and $`|N(u_1)\cap W|\ge r`$, thus $`|W\setminus T_3|\ge r`$. On the other hand $`T_3`$ is disjoint from $`T_2`$ and $`T_4`$, so $`T_3\subseteq^*(T_1\setminus T_4)\cup W`$ and $`|T_3\cap W|\ge r`$. Hence $`2r\le\frac13`$, and $`\Gamma`$ is substantial.

For $`z\in\Gamma`$ the set $`N(z)`$ is disjoint from $`T_2`$ and $`T_4`$, so $`N(z)\subseteq^*(T_1\setminus T_4)\cup W`$. If both $`N(z)\cap(T_1\setminus T_4)`$ and $`N(z)\cap W`$ are substantial, then there are $`x\in X\cap T_1`$ and $`w\in W`$ in $`N(z)`$ to which (a) applies, but $`z`$ is a common neighbour of $`x`$ and $`w`$. So for every $`z\in\Gamma`$ either $`N(z)\approx W`$, or $`N(z)\subseteq^*T_1\setminus T_4`$; in the second case $`r=0`$ and $`N(z)\approx T_1`$.

*Suppose $`r>0`$.* Take $`z\in\Gamma`$. Then $`N(z)\approx W`$ and $`|N(u_1)\cap W|\ge r>0`$, so $`u_1\,R\,z`$, against (c).

*Suppose $`r=0`$.* Then $`T_4\approx T_2\approx\Gamma`$ and $`X\approx T_1`$. Let $`\Gamma_1`$ be the set of $`z\in\Gamma`$ with $`N(z)\approx T_1`$. If $`\Gamma_1`$ is substantial, take one $`z\in\Gamma_1`$. By (b), almost all $`w\in W`$ have $`N(w)\cap N(z)=\emptyset`$, so $`N(w)\cap T_1`$ is null. As $`N(w)\cap W=\emptyset`$ for almost all $`w \in W`$ (such $`w`$ are neighbours of $`u_4`$), $`N(w)\approx T_2`$. So $`W`$ is almost complete to $`T_2`$, but the elements of $`\Gamma_1`$ have only few neighbours in $`W`$, a contradiction. So $`\Gamma_1`$ is null and $`T_2`$ is almost complete to $`W`$. By (c), $`N(u_1)\cap N(z)=\emptyset`$ for some $`z`$ with $`N(z)\approx W`$, so $`N(u_1)\subseteq^*\Gamma`$ and $`N(u_1)\approx T_2`$. By (a), $`x\in X\cap T_1`$ is apart from almost all $`w\in W`$, and almost all of these $`w`$ satisfy $`N(w)\supseteq^*T_2`$. So $`N(x)\cap T_2`$ is null, and since $`N(x)\cap(X\cup T_1)=\emptyset`$, $`N(x)\approx W`$. Now choose $`z\in T_2\cap N(u_1)`$ with $`N(z)\approx W`$. Then $`x\,R\,z`$, against (d).

This proves Lemma 6. $`\square`$

A useful special case: if $`v`$ is linked with $`c_2`$ and $`c_3`$, then the only possible pair is $`\{4,1\}`$, so

```math
v\,R\,c_2,\ v\,R\,c_3\ \Rightarrow\ v\,D\,c_1,\ v\,D\,c_4. \tag{5}
```

Also, no vertex is linked with three consecutive vertices of a 5-cycle.

## 6. When all sets $`D(v)`$ have two elements

**Lemma 7.** For all large $`k`$ the following holds for every 5-cycle $`C`$. There is no edge $`vw`$ with $`D(v)=\{1,4\}`$ and $`D(w)=\{1,3\}`$.

*Proof.* Let $`X=N(v)`$, $`Y=N(w)`$. The vertices $`v,w,c_1`$ are pairwise apart, so $`V\approx X\cup Y\cup T_1`$ by (P). The reflection $`i\mapsto2-i`$ together with the exchange of $`v`$ and $`w`$ preserves the situation. We call it the mirror.

Both $`v`$ and $`w`$ are linked with $`c_0`$ and $`c_2`$. Take any $`x\in X\cap T_2`$ and $`y\in Y\cap T_2`$. Then $`K=(v,w,y,c_2,x)`$ is a 5-cycle. The vertex $`c_4`$ is linked with $`w`$ and with $`c_2`$, which are the vertices number 1 and 3 of $`K`$, so Lemma 6 leaves for $`D_K(c_4)`$ only the pairs $`\{0,2\}`$ and $`\{2,4\}`$, and $`c_4\,D\,y`$. The vertex $`c_0`$ is linked with $`v`$, $`w`$ and $`c_2`$, the vertices number 0, 1 and 3, so $`\{2,4\}\subseteq D_K(c_0)`$, that is $`c_0\,D\,y`$ and $`c_0\,D\,x`$. With the mirror statement we have

* every $`y\in Y\cap T_2`$ is apart from $`c_2,c_4,c_0`$;
* every $`x\in X\cap T_0`$ is apart from $`c_0,c_3,c_2`$.

Take $`y\in Y\cap T_2`$. By (P), $`V\approx N(y)\cup T_4\cup T_0`$, and $`N(y)`$ is disjoint from $`Y`$ and $`T_2`$, so $`T_2\subseteq^*T_4\cup T_0`$. By the mirror, $`X\subseteq^*T_3\cup T_2`$. Now almost every $`x\in X\cap T_2`$ lies in $`T_4\cup T_0`$. It is not in $`T_4`$ as $`v\,D\,c_4`$. If it is in $`T_0`$, then it is apart from $`c_3`$ by the second item, but $`x\in T_2`$ is linked with $`c_3`$. So $`X\cap T_2`$ is null, and $`X\approx T_3`$. The mirror gives $`Y\approx T_4`$. The set $`T_2`$ is disjoint from $`T_1`$ and $`T_3`$, so $`T_2\approx Y`$, and by the mirror $`T_0\approx X`$. For almost all $`y\in Y`$ we have $`y\in T_2\cap T_4`$ and $`N(y)\approx V\setminus(T_4\cup T_0)\approx T_1`$. In the same way almost all $`x\in X`$ satisfy $`x\in T_0\cap T_3`$ and $`N(x)\approx T_1`$. Take such $`x`$ and $`y`$. In (E) for $`(c_0,x)`$ and $`(c_2,y)`$ all four pairs are linked: $`c_0\,R\,c_2`$ by $`c_1`$, $`c_0\,R\,y`$ by $`c_4`$, $`x\,R\,c_2`$ by $`c_3`$, $`x\,R\,y`$ by a vertex of $`T_1`$. This is a contradiction. $`\square`$

**Corollary 8.** For all large $`k`$ and every 5-cycle $`C`$ of $`G_k`$ there is a vertex $`v`$ with $`|D_C(v)|\ge3`$.

*Proof.* Otherwise, by Lemma 6, every vertex $`v`$ has $`D(v)=\{f(v)-1,f(v)+1\}`$ for a unique $`f(v)\in\mathbb Z_5`$. Let $`vw`$ be an edge. If $`f(v)=f(w)=i`$, then $`v`$ and $`w`$ are both linked with $`c_{i+2}`$ and $`c_{i+3}`$, against Lemma 3. If $`f(w)=f(v)+2`$ or $`f(v)=f(w)+2`$, a rotation gives the situation of Lemma 7. So $`f(v)`$ and $`f(w)`$ differ by 1, and $`f`$ is a homomorphism to $`C_5`$, a contradiction. $`\square`$

## 7. The structure of the remaining graphs

**Lemma 9.** There are adjacent vertices $`b,c`$ and a vertex $`s`$ such that, with $`B=N(b)`$, $`C'=N(c)`$ and $`M=V\setminus(B\cup C')`$, all three sets have measure $`\frac13`$ and $`N(s)\approx M`$.

*Proof.* Take a 5-cycle $`C`$ and a vertex $`v`$ with $`|D(v)|\ge3`$. Every subset of $`\mathbb Z_5`$ with at least three elements contains a set $`\{a,a+2,a+3\}`$ or is equal to $`\{a-1,a,a+1\}`$ for some $`a`$ (sets with four or five elements contain a set of the first kind). Let $`a=0`$ after a rotation.

In the first case $`v,c_2,c_3`$ are pairwise apart. By (P) we can take $`b=c_2`$, $`c=c_3`$, $`s=v`$.

In the second case $`v,c_0,c_1`$ are pairwise apart, and so are $`v,c_0,c_4`$. By (P), $`T_1\approx V\setminus(N(v)\cup T_0)\approx T_4`$, and this set has measure $`\frac13`$. Now $`T_2`$ is disjoint from $`T_1`$ and $`T_3`$, and $`T_3`$ is disjoint from $`T_4\approx T_1`$. So $`V\approx T_1\cup T_2\cup T_3`$ is a partition with parts of measure $`\frac13`$, and we take $`b=c_2`$, $`c=c_3`$, $`s=c_1`$. $`\square`$

Fix $`b,c,s`$. If a vertex $`x`$ is linked with $`b`$ and with $`c`$, then there are $`z\in N(x)\cap B`$ and $`z'\in N(x)\cap C'`$, and $`(x,z,b,c,z')`$ is a 5-cycle. By (5),

> **(6)** If $`x`$ and $`u`$ are both linked with $`b`$ and with $`c`$, then $`u`$ is apart from all vertices of $`N(x)\cap(B\cup C')`$.

Let $`M^g`$, $`M^b`$, $`M^c`$ be the sets of all $`x\in M`$ that are linked with both $`b`$ and $`c`$, only with $`b`$, only with $`c`$. Almost all $`x\in M`$ are neighbours of $`s`$, so $`N(x)\cap M`$ is null and $`N(x)\subseteq^*B\cup C'`$. So almost all $`x\in M`$ lie in one of the three sets. For almost all $`x\in M^b`$ we have $`N(x)\approx B`$, and for almost all $`x\in M^c`$ we have $`N(x)\approx C'`$.

We say that the *path structure* holds if there are a partition $`V\approx P_1\cup P_2\cup P_3\cup P_4`$ and a vertex $`s'`$ with

```math
|P_2|=|P_3|=|P_1\cup P_4|=\tfrac13,\qquad N(s')\approx P_1\cup P_4,
```

and $`N(x)\approx P_2`$ for almost all $`x\in P_1`$, $`N(x)\approx P_3`$ for almost all $`x\in P_4`$, $`N(x)\subseteq^*P_1\cup P_3`$ for almost all $`x\in P_2`$, $`N(x)\subseteq^*P_2\cup P_4`$ for almost all $`x\in P_3`$. One of the sets $`P_1,P_4`$ may be null.

We say that the *pentagon structure* holds if, possibly after exchanging $`b`$ and $`c`$, there is a partition $`V\approx Y_0\cup\dots\cup Y_4`$ with limit measures $`y_0,\dots,y_4`$ such that the following is true.

1. $`B=Y_1\cup Y_3`$, $`Y_4\subseteq C'`$ and $`C'\setminus Y_4\subseteq Y_2`$.
2. All $`y_i`$ are positive, and with $`m=\frac13-y_0\geq 0`$ we have $`y_1+y_3=\frac13`$, $`y_2+y_4=\frac13+m`$, $`m\le y_3\le y_4\le\frac13`$, $`|C'\setminus Y_4|=\frac13-y_4`$.
3. For almost all $`x\in Y_i`$ we have $`N(x)\subseteq^*Y_{i-1}\cup Y_{i+1}`$, and both $`N(x)\cap Y_{i-1}`$ and $`N(x)\cap Y_{i+1}`$ have measure at least $`\kappa`$, for a constant $`\kappa>0`$.
4. $`Y_2`$ is almost complete to $`Y_1`$ and to $`Y_3`$.
5. A vertex that is linked with $`b`$ and with $`c`$ is apart from every vertex of $`Y_1\cup Y_4`$. Every vertex of $`Y_0`$ is linked with $`b`$ and with $`c`$.

**Lemma 10.** The path structure or the pentagon structure holds.

*Proof.* For $`\eta>0`$ let $`M_\eta`$ be the set of all $`x\in M`$ with $`|N(x)\cap B|\ge\eta`$ and $`|N(x)\cap C'|\ge\eta`$.

*Case 1.* For every fixed $`\eta>0`$ the set $`M_\eta`$ is null. Then almost all $`x\in M`$ satisfy $`N(x)\approx B`$ or $`N(x)\approx C'`$. Let $`P_1`$ and $`P_4`$ be the sets of the $`x\in M`$ with $`|N(x)\cap B|>|N(x)\cap C'|`$ and with $`|N(x)\cap B|\le|N(x)\cap C'|`$, and $`P_2=B`$, $`P_3=C'`$, $`s'=s`$. For $`x\in B`$ we have $`N(x)\cap B=\emptyset`$, and by double counting almost all $`x\in B`$ have null $`N(x)\cap P_4`$. The same holds for $`C'`$ and $`P_1`$. This is the path structure.

*Case 2.* For some $`\eta>0`$ the set $`M_\eta`$ is substantial (for a subsequence).

First, $`M^b`$ and $`M^c`$ are not both substantial. Suppose they are. Let $`z\in B`$. Then $`N(z)\cap B=\emptyset`$, and $`N(z)\cap M^c=\emptyset`$ since the vertices of $`M^c`$ are apart from $`b`$. So $`|N(z)\cap C'|\ge\frac13-|M\setminus M^c|=|M^c|>0`$. In the same way every $`z'\in C'`$ satisfies $`|N(z')\cap B|\ge|M^b|>0`$. By double counting, almost all $`z\in B`$ have a neighbour $`x\in M^b\cap N(s)`$ with $`N(x)\approx B`$, and almost all $`z'\in C'`$ have a neighbour $`x'\in M^c\cap N(s)`$ with $`N(x')\approx C'`$. Take $`g\in M_\eta`$, and $`z\in N(g)\cap B`$, $`z'\in N(g)\cap C'`$ with such neighbours $`x`$, $`x'`$. In (E) for $`(x,z)`$ and $`(x',z')`$ all four pairs are linked: $`x\,R\,x'`$ by $`s`$, $`z\,R\,z'`$ by $`g`$, $`x\,R\,z'`$ since $`N(x)\approx B`$ and $`N(z')\cap B`$ is substantial, $`x'\,R\,z`$ in the same way. This is a contradiction.

Exchange $`b`$ and $`c`$ if necessary, so that $`M^c`$ is null. Let

```math
Y_0=M^g,\quad Y_1=B\cap N(M^g),\quad Y_3=B\setminus Y_1,\quad Y_4=C'\cap N(M^g),\quad Y_2=(C'\setminus Y_4)\cup M^b,
```

where $`N(M^g)`$ is the set of all vertices with a neighbour in $`M^g`$. Property 5 is (6). Also:

* There is no edge between $`Y_1`$ and $`Y_4`$. If $`z\in Y_1`$ and $`z'\in Y_4`$ are adjacent, let $`x\in M^g`$ be a neighbour of $`z'`$. Then $`z'`$ is a common neighbour of $`x`$ and $`z`$, against property 5.
* For $`x\in Y_0`$, $`N(x)\cap B\subseteq Y_1`$ and $`N(x)\cap C'\subseteq Y_4`$, so $`N(x)\subseteq^*Y_1\cup Y_4`$ for almost all $`x\in Y_0`$.
* For $`z\in Y_1`$, $`N(z)`$ is disjoint from $`B`$ and from $`Y_4`$, so $`N(z)\subseteq^*Y_0\cup Y_2`$.
* For $`z\in C'\setminus Y_4`$, $`N(z)`$ is disjoint from $`C'`$, from $`M^g`$, and from $`M^b`$ (whose vertices are apart from $`c`$). So $`N(z)\subseteq^*B`$, that is $`N(z)\approx B`$. Almost all $`x\in M^b`$ also have $`N(x)\approx B`$. So $`N(x)\approx B=Y_1\cup Y_3`$ for almost all $`x\in Y_2`$.
* For $`z\in Y_3`$, $`N(z)`$ is disjoint from $`B`$ and from $`M^g`$, so $`N(z)\subseteq^*Y_2\cup Y_4`$.
* For $`z\in Y_4`$, $`N(z)`$ is disjoint from $`C'`$, from $`Y_1`$ and from $`M^b`$, so $`N(z)\subseteq^*Y_3\cup Y_0`$.

Let $`m=|M^b|=\frac13-y_0`$. Then $`y_1+y_3=|B|=\frac13`$ and $`y_2+y_4=|C'|+m=\frac13+m`$, and $`|C'\setminus Y_4|=\frac13-y_4`$. For $`g\in M_\eta`$ we have $`N(g)\cap B\subseteq Y_1`$ and $`N(g)\cap C'\subseteq Y_4`$, so $`y_1,y_4\ge\eta>0`$; and $`y_0\ge|M_\eta|>0`$. The degrees of the vertices in $`Y_4`$ and in $`Y_0`$ give $`y_3+y_0\ge\frac13`$ and $`y_1+y_4\ge\frac13`$, that is $`y_3\ge m`$ and $`y_4\ge y_3`$.

*Case 2a: $`y_2>0`$ and $`y_3>0`$.* We show property 3; the other properties are already proved. For almost all vertices, the measure of $`N(x)\cap Y_j`$ can be bounded below as follows.

* $`x\in Y_2`$: $`N(x)\approx Y_1\cup Y_3`$. So $`Y_1`$ and $`Y_3`$ are almost complete to $`Y_2`$.
* $`x\in Y_0`$, $`j=4`$: at least $`\frac13-y_1=y_3>0`$.
* $`x\in Y_0`$, $`j=1`$: at least $`\frac13-y_4`$. If $`y_4=\frac13`$, then $`y_2=m`$, and the vertices of $`Y_1`$ have at least $`\frac13-y_2=y_0`$ in $`Y_0`$, so $`Y_1`$ is almost complete to $`Y_0`$, and the measure is $`y_1>0`$.
* $`x\in Y_1`$, $`j=0`$: at least $`\frac13-y_2=y_4-m`$. If $`y_4=m`$, then $`y_3=m`$ and $`y_1+y_4=\frac13`$, so $`Y_0`$ is almost complete to $`Y_1`$, and the measure is $`y_0>0`$.
* $`x\in Y_3`$, $`j=4`$: at least $`\frac13-y_2=y_4-m`$. If $`y_4=m`$, then $`y_3=m`$ and $`y_3+y_0=\frac13`$, so $`Y_4`$ is almost complete to $`Y_3`$, and the measure is $`y_4>0`$.
* $`x\in Y_4`$, $`j=0`$: at least $`\frac13-y_3=y_1>0`$.
* $`x\in Y_4`$, $`j=3`$: at least $`\frac13-y_0=m`$. If $`m=0`$, then the vertices of $`Y_3`$ have at least $`\frac13-y_2=y_4`$ in $`Y_4`$, so $`Y_3`$ is almost complete to $`Y_4`$, and the measure is $`y_3>0`$.

*Case 2b: $`y_3=0`$.* Then $`m=0`$, $`y_0=y_1=\frac13`$, $`y_2+y_4=\frac13`$ and $`C'\approx Y_2\cup Y_4`$. The path structure holds with $`(P_1,P_2,P_3,P_4)=(Y_4,Y_0,Y_1,Y_2)`$ and $`s'=c`$.

*Case 2c: $`y_2=0`$.* Since $`y_2=\frac13-y_4+m`$ and $`y_4\le\frac13`$, we have $`m=0`$, $`y_4=y_0=\frac13`$ and $`y_1+y_3=\frac13`$. The path structure holds with $`(P_1,P_2,P_3,P_4)=(Y_3,Y_4,Y_0,Y_1)`$ and $`s'=b`$. $`\square`$

It remains to show that the path structure and the pentagon structure make $`G_k`$ $`C_5`$-colourable for large $`k`$.

## 8. The path structure

Let $`p=|P_1|`$ and $`q=|P_4|`$, so $`p+q=\frac13`$. Let $`P_j^\circ\subseteq P_j`$ be the set of the typical vertices: those that satisfy the statements for almost all vertices of $`P_j`$ in the definition and in this section, with one common error bound tending to 0, and $`P_1^\circ,P_4^\circ\subseteq N(s')`$. The set $`P_j\setminus P_j^\circ`$ is null.

### 8.1. $`p,q>0`$

$`P_1`$ and $`P_2`$ are almost complete to each other, and so are $`P_3`$ and $`P_4`$. For $`x\in P_2^\circ`$, $`|N(x)\cap P_3|\ge\frac13-p=q`$, for $`x\in P_3^\circ`$, $`|N(x)\cap P_2|\ge p`$. The structure is symmetric under $`P_j\leftrightarrow P_{5-j}`$. We call this the mirror. For every vertex $`u`$ let

```math
S(u)=\{\,j:\ N(u)\cap P_j^\circ\neq\emptyset\,\}.
```

Then $`S(u)\ne\emptyset`$ and $`N(u)\subseteq^*\bigcup_{j\in S(u)}P_j`$.

*$`S(u)`$ contains no two consecutive numbers.* Suppose $`e\in N(u)\cap P_1^\circ`$ and $`e'\in N(u)\cap P_2^\circ`$. Choose one after the other $`p_1\in P_1^\circ\cap N(e')`$, $`p_2\in P_2^\circ\cap N(p_1)\cap N(e)`$, $`p_3\in P_3^\circ\cap N(p_2)`$, $`p_4\in P_4^\circ\cap N(p_3)`$. Then $`(s',p_1,p_2,p_3,p_4)`$ is a 5-cycle, and $`u`$ is linked with $`s'`$ by $`e`$, with $`p_1`$ by $`e'`$, with $`p_2`$ by $`e`$. This contradicts Lemma 6. The mirror excludes $`\{3,4\}`$. Suppose $`e\in N(u)\cap P_2^\circ`$ and $`e'\in N(u)\cap P_3^\circ`$. Take $`p_1\in P_1^\circ\cap N(e)`$ and $`p_4\in P_4^\circ\cap N(e')`$. In (E) for $`(p_1,e)`$ and $`(p_4,e')`$ all pairs are linked: $`p_1\,R\,p_4`$ by $`s'`$, $`e\,R\,e'`$ by $`u`$, $`p_1\,R\,e'`$ by a vertex of $`P_2`$, $`e\,R\,p_4`$ by a vertex of $`P_3`$. This is a contradiction.

As $`p,q<\frac13`$, $`S(u)`$ is not $`\{1\}`$ or $`\{4\}`$. So $`S(u)`$ is one of $`\{1,4\},\{1,3\},\{2,4\},\{2\},\{3\}`$, and we say that $`u`$ has type $`0`$, $`2`$, $`3`$, $`2'`$, $`3'`$ in this order. Type $`0`$ means $`N(u)\approx P_1\cup P_4`$, type $`2'`$ means $`N(u)\approx P_2`$, type $`3'`$ means $`N(u)\approx P_3`$. Adjacent vertices have disjoint neighbourhoods of measure at least $`\frac13`$. Therefore the following pairs of types do not occur at an edge: $`00`$, $`22`$, $`33`$, $`2'2'`$, $`3'3'`$ (the unions $`P_1\cup P_4`$, $`P_1\cup P_3`$, $`P_2\cup P_4`$, $`P_2`$, $`P_3`$ have measure less than $`\frac23`$), $`23'`$ and $`32'`$ (a vertex $`w`$ of type 2 adjacent to a vertex of type $`3'`$ would have $`N(w)\subseteq^*P_1`$).

*An edge $`uw`$ of type $`02`$ does not occur.* Let $`u`$ have type 0 and $`w`$ type 2. Take $`e\in N(w)\cap P_1^\circ`$, $`e'\in N(u)\cap P_1^\circ`$, $`z\in N(w)\cap P_3^\circ`$. In (E) for $`(w,z)`$ and $`(s',e')`$ all pairs are linked: $`w\,R\,s'`$ by $`e`$, $`w\,R\,e'`$ by $`u`$, $`z\,R\,s'`$ by a vertex of $`P_4`$, $`z\,R\,e'`$ by a vertex of $`P_2`$. This is a contradiction. The mirror excludes type $`03`$.

*There is no edge $`gh`$ with $`g`$ of type $`2'`$ and $`h`$ of type $`3'`$ such that both $`g`$ and $`h`$ have neighbours of type 0.* Let $`v_1\in N(g)`$ and $`v_2\in N(h)`$ have type 0. Take $`z\in N(h)\cap P_3^\circ`$ and $`y\in P_1^\circ\cap N(v_1)\cap N(v_2)`$. In (E) for $`(h,z)`$ and $`(v_1,y)`$ all pairs are linked: $`h\,R\,v_1`$ by $`g`$, $`h\,R\,y`$ by $`v_2`$, $`z\,R\,v_1`$ by a vertex of $`P_4`$, $`z\,R\,y`$ by a vertex of $`P_2`$. This is a contradiction.

Define $`f`$ on types $`0,2,3`$ by the number of the type. A vertex of type $`2'`$ gets colour 1 if it has a neighbour of type 0, and colour 3 otherwise. A vertex of type $`3'`$ gets colour 4 if it has a neighbour of type 0, and colour 2 otherwise. The types at an edge are $`23`$, $`02'`$, $`03'`$, $`22'`$, $`33'`$ or $`2'3'`$. The colours are $`\{2,3\}`$; $`\{0,1\}`$; $`\{0,4\}`$; $`\{2,1\}`$ or $`\{2,3\}`$; $`\{3,4\}`$ or $`\{3,2\}`$; and for $`2'3'`$ one of $`\{1,2\}`$, $`\{3,4\}`$, $`\{3,2\}`$, since $`\{1,4\}`$ has been excluded. So $`f`$ is a homomorphism to $`C_5`$, a contradiction.

### 8.2. $`p=0`$ or $`q=0`$

By the mirror let $`q=0`$. Let $`L=P_2`$ and $`R=P_1\cup P_3`$. Then $`V\approx L\cup R`$, $`|L|=\frac13`$, $`|R|=\frac23`$, almost all $`x\in R`$ satisfy $`N(x)\approx L`$, and by double counting almost all $`x\in L`$ satisfy $`N(x)\approx R`$. Let $`L^\circ,R^\circ`$ be the sets of these typical vertices.

No vertex $`u`$ has neighbours $`e\in L^\circ`$ and $`e'\in R^\circ`$: if $`N(u)\cap R`$ is substantial, it meets $`N(e)`$, and if $`N(u)\cap L`$ is substantial, it meets $`N(e')`$, and both give a triangle. So every vertex is either an *$`L`$-vertex*, with $`N(u)\approx L`$, or an *$`R`$-vertex*, with $`N(u)\subseteq^*R`$. (The names refer to the neighbourhoods: almost all elements of $`R`$ are $`L`$-vertices, and almost all elements of $`L`$ are $`R`$-vertices.) Two $`L`$-vertices are not adjacent. If two $`R`$-vertices $`o,o'`$ are adjacent, then $`N(o)`$ and $`N(o')`$ are disjoint sets of measure $`\frac13`$ and $`N(o)\cup N(o')\approx R`$. If there is no such edge, then $`G_k`$ is bipartite, a contradiction. So let $`tt'`$ be an edge between $`R`$-vertices.

Let $`oo'`$ be another edge between $`R`$-vertices. By Lemma 3 one of the vertices $`o,o'`$ is apart from one of $`t,t'`$. As the neighbourhoods are complementary in $`R`$ up to null sets, either $`N(o)\approx N(t)`$ and $`N(o')\approx N(t')`$, or $`N(o)\approx N(t')`$ and $`N(o')\approx N(t)`$. Let $`O_1`$ and $`O_2`$ be the sets of $`R`$-vertices $`o`$ that have a neighbour which is an $`R`$-vertex, with $`N(o)\approx N(t)`$ and with $`N(o)\approx N(t')`$, respectively (to be definite: with $`|N(o)\cap N(t)|>|N(o)\cap N(t')|`$ for $`O_1`$, and all others in $`O_2`$). Every edge between $`R`$-vertices joins $`O_1`$ and $`O_2`$.

*No $`L`$-vertex has neighbours in both $`O_1`$ and $`O_2`$.* Suppose that $`u`$ is adjacent to $`o_1\in O_1`$ and $`o_2\in O_2`$. Let $`o_1'\in O_2`$ be a neighbour of $`o_1`$ and $`o_2'\in O_1`$ a neighbour of $`o_2`$. Take $`z_1\in R^\circ\cap N(o_1)\cap N(o_2')`$ and $`z_2\in R^\circ\cap N(o_2)\cap N(o_1')`$. In (E) for $`(o_1,z_1)`$ and $`(o_2,z_2)`$ all pairs are linked: $`o_1\,R\,o_2`$ by $`u`$, $`o_1\,R\,z_2`$ by $`o_1'`$, $`z_1\,R\,o_2`$ by $`o_2'`$, $`z_1\,R\,z_2`$ by a vertex of $`L`$. This is a contradiction.

Give colour 2 to $`O_1`$, colour 3 to $`O_2`$, colour 0 to all other $`R`$-vertices, colour 1 to the $`L`$-vertices with a neighbour in $`O_1`$, and colour 4 to all other $`L`$-vertices. This is a homomorphism to $`C_5`$: $`R`$-vertices of colour 0 have only neighbours of colours 1 and 4, vertices in $`O_1`$ only of colours 3 and 1, vertices in $`O_2`$ only of colours 2 and 4. This is a contradiction.

## 9. The pentagon structure

Let $`Y_i^\circ\subseteq Y_i`$ be the sets of typical vertices, for which properties 3 and 4 hold with one common error bound tending to 0. So $`Y_i\setminus Y_i^\circ`$ is null. For typical vertices we have the following.

> **(7)** Every vertex of $`Y_2^\circ`$ is linked with every vertex of $`Y_0^\circ`$ (by a vertex of $`Y_1`$) and with every vertex of $`Y_4^\circ`$ (by a vertex of $`Y_3`$). Every vertex of $`Y_1^\circ`$ is linked with every vertex of $`Y_3^\circ`$ (by a vertex of $`Y_2`$).

> **(8)** For every $`x\in Y_0^\circ`$ the set of $`z\in Y_3`$ linked with $`x`$ is substantial. For every $`w\in Y_4^\circ`$ the set of $`z\in Y_1`$ linked with $`w`$ is substantial.

For (8), $`x\in Y_0^\circ`$ has a neighbour in $`Y_4^\circ`$, which has at least $`\kappa`$ neighbours in $`Y_3`$; and $`w\in Y_4^\circ`$ has a neighbour in $`Y_0^\circ`$, which has at least $`\kappa`$ neighbours in $`Y_1`$.

For every vertex $`u`$ let $`S(u)=\{j:N(u)\cap Y_j^\circ\ne\emptyset\}`$. Then $`S(u)\neq\emptyset`$ and $`N(u)\subseteq^*\bigcup_{j\in S(u)}Y_j`$.

**Lemma 11.** $`S(u)`$ contains no two consecutive elements of $`\mathbb Z_5`$. So $`S(u)\subseteq\{i-1,i+1\}`$ for some $`i`$.

*Proof.* Suppose that $`u`$ has neighbours $`e\in Y_j^\circ`$ and $`e'\in Y_{j+1}^\circ`$.

*$`j=1`$ or $`j=2`$.* Let $`a`$ be the one of $`e,e'`$ in $`Y_2^\circ`$, and $`a'`$ the other one, in $`Y_1^\circ\cup Y_3^\circ`$. Choose one after the other $`x\in Y_0^\circ`$, $`z_1\in Y_1^\circ\cap N(x)\cap N(a)`$, $`z_4\in Y_4^\circ\cap N(x)`$, $`z_3\in Y_3^\circ\cap N(z_4)\cap N(a)`$, $`z_2\in Y_2^\circ\cap N(z_1)\cap N(z_3)\cap N(a')`$. This is possible by properties 3 and 4. Then $`(x,z_1,z_2,z_3,z_4)`$ is a 5-cycle and $`u`$ is linked with $`z_1`$ and $`z_3`$ by $`a`$ and with $`z_2`$ by $`a'`$, against Lemma 6.

*$`j=3`$.* Here $`e\in Y_3\subseteq B`$ and $`e'\in Y_4\subseteq C'`$, so $`u`$ is linked with $`b`$ and $`c`$. By property 5, $`u`$ is apart from all vertices of $`Y_4`$. But $`e`$ has a neighbour $`w\in Y_4`$, and $`e`$ is a common neighbour of $`u`$ and $`w`$.

*$`j=4`$.* Now $`e\in Y_4^\circ`$ and $`e'\in Y_0^\circ`$. Let $`Q=N(e)\cap Y_0^\circ`$ and $`P=N(e')\cap Y_4^\circ`$; both are substantial. Suppose there is an edge $`x'w'`$ with $`x'\in Q`$, $`w'\in P`$. Take $`z'\in N(x')\cap Y_1`$. Then $`(x',z',b,c,w')`$ is a 5-cycle, and $`u`$ is linked with $`x'`$ by $`e`$, with $`c`$ by $`e`$ and with $`w'`$ by $`e'`$. These are three consecutive vertices, against Lemma 6. So there is no such edge. The vertices of $`Y_4^\circ`$ have at least $`\frac13-y_3=y_1`$ in $`Y_0`$. So $`|Q|\ge y_1`$, and a vertex of $`P`$ has at least $`y_1`$ in $`Y_0\setminus Q`$. Hence $`y_0\ge2y_1`$. In the same way the vertices of $`Y_0^\circ`$ have at least $`\frac13-y_1=y_3`$ in $`Y_4`$, and $`y_4\ge2y_3`$. As $`y_0\le\frac13`$, we get $`y_1\le\frac16`$, $`y_3\ge\frac16`$, $`y_4\ge\frac13`$. So equality holds, in particular $`y_0=\frac13`$, $`m=0`$, $`y_4=\frac13`$ and $`y_2=\frac13+m-y_4=0`$, a contradiction.

*$`j=0`$.* Now $`e\in Y_0^\circ`$ and $`e'\in Y_1^\circ`$. Let $`Q=N(e')\cap Y_0^\circ`$ and $`P=N(e)\cap Y_1^\circ`$; both are substantial. If there is an edge $`x'z'`$ with $`x'\in Q`$, $`z'\in P`$, take $`w\in N(x')\cap Y_4`$. Then $`(x',z',b,c,w)`$ is a 5-cycle and $`u`$ is linked with $`x'`$ by $`e'`$, with $`z'`$ by $`e`$ and with $`b`$ by $`e'\in B`$, against Lemma 6. So there is no such edge. The vertices of $`Y_1^\circ`$ have at least $`\frac13-y_2=y_4-m`$ in $`Y_0`$, so as before $`y_0\ge2(y_4-m)`$, and the vertices of $`Y_0^\circ`$ have at least $`\frac13-y_4`$ in $`Y_1`$, so $`y_1\ge2(\frac13-y_4)`$. The first inequality is $`y_4\le\frac16+\frac m2`$. The second one gives $`y_3=\frac13-y_1\le2y_4-\frac13\le m`$. As $`y_3\ge m`$, equality holds, so $`y_3=m`$ and $`y_4=\frac16+\frac m2<\frac13`$ (note $`m=\frac13-y_0<\frac13`$). Then $`y_3+y_0=\frac13`$, so $`Y_4`$ is almost complete to $`Y_0`$. The set $`C'\setminus Y_4\subseteq Y_2`$ has measure $`\frac13-y_4>0`$. Take $`z_2\in Y_2^\circ\cap C'\cap N(e')`$, and $`w\in N(e)\cap Y_4`$ with $`N(w)\supseteq^*Y_0`$. In (E) for $`(z_2,e')`$ and $`(w,e)`$ all pairs are linked: $`z_2\,R\,w`$ by $`c`$, $`e'\,R\,e`$ by $`u`$, $`z_2\,R\,e`$ by (7), $`e'\,R\,w`$ by a vertex of $`Y_0`$. This is a contradiction. $`\square`$

A vertex $`u`$ is *mixed* if $`|S(u)|=2`$. Then $`S(u)=\{i-1,i+1\}`$ for a unique $`i`$, and we put $`f(u)=i`$. If $`S(u)=\{j\}`$, then $`u`$ is *pure* of type $`j`$, and $`N(u)\subseteq^*Y_j`$, so $`y_j\ge\frac13`$.

**Lemma 12.** If $`uw`$ is an edge and both $`u`$ and $`w`$ are mixed, then $`f(u)`$ and $`f(w)`$ differ by 1.

*Proof.* *$`f(u)=f(w)=i`$.* Then $`y_{i-1}+y_{i+1}\ge\frac23`$, since $`N(u)`$ and $`N(w)`$ are disjoint. But by property 2 the five sums are $`y_1+y_4<\frac23`$ (as $`y_1<\frac13`$), $`y_0+y_2=\frac23-y_4<\frac23`$, $`y_1+y_3=\frac13`$, $`y_2+y_4=\frac13+m<\frac23`$ and $`y_3+y_0<\frac23`$ (as $`y_3<\frac13`$).

*$`f(u)=j-1`$ and $`f(w)=j+1`$.* Then $`S(u)=\{j-2,j\}`$ and $`S(w)=\{j,j+2\}`$. Take $`e\in N(u)\cap Y_j^\circ`$ and $`e'\in N(w)\cap Y_j^\circ`$. We find two edges for which all four pairs in (E) are linked. In all cases $`w\,R\,e`$ by $`u`$, and $`u\,R\,e'`$ by $`w`$.

* $`j=2`$, $`S(u)=\{0,2\}`$, $`S(w)=\{2,4\}`$. Let $`w_4\in N(w)\cap Y_4^\circ`$. By (8) and since $`e,e'\in Y_2^\circ`$, there is $`z\in Y_1^\circ\cap N(e)\cap N(e')`$ linked with $`w_4`$. The edges $`(w,w_4)`$ and $`(z,e)`$: $`w\,R\,z`$ by $`e'`$, $`w\,R\,e`$, $`w_4\,R\,z`$, $`w_4\,R\,e`$ by (7).
* $`j=1`$, $`S(u)=\{4,1\}`$, $`S(w)=\{1,3\}`$. Since $`|Y_1\cup Y_3|=\frac13`$, $`N(w)\approx Y_1\cup Y_3`$. Let $`x\in Y_0^\circ\cap N(e)`$. By (8) there is $`z\in Y_3^\circ\cap N(w)`$ linked with $`x`$. The edges $`(w,z)`$ and $`(x,e)`$: $`w\,R\,x`$ by a vertex of $`Y_1`$, $`w\,R\,e`$, $`z\,R\,x`$, $`z\,R\,e`$ by (7).
* $`j=3`$, $`S(u)=\{1,3\}`$, $`S(w)=\{3,0\}`$. Again $`N(u)\approx Y_1\cup Y_3`$. Let $`x\in N(w)\cap Y_0^\circ`$. By (8) there is $`z\in N(u)\cap Y_3^\circ`$ linked with $`x`$. Let $`z_2\in Y_2^\circ\cap N(z)\cap N(e')`$. The edges $`(w,x)`$ and $`(z_2,z)`$: $`w\,R\,z_2`$ by $`e'`$, $`w\,R\,z`$ by $`u`$, $`x\,R\,z_2`$ by (7), $`x\,R\,z`$.
* $`j=4`$, $`S(u)=\{2,4\}`$, $`S(w)=\{4,1\}`$. The disjoint sets $`N(u)`$ and $`N(w)`$ are contained in $`Y_2\cup Y_4\cup Y_1`$ up to null sets, so $`y_3+y_0\le\frac13`$, that is $`y_3\le m`$, and $`y_3=m`$. Then $`y_3+y_0=\frac13`$, so the typical vertices $`e,e'`$ of $`Y_4`$ satisfy $`N(e)\approx N(e')\approx Y_3\cup Y_0`$. Let $`z_2\in N(u)\cap Y_2^\circ`$ and $`x\in Y_0^\circ\cap N(e)\cap N(e')`$. The edges $`(u,z_2)`$ and $`(x,e')`$: $`u\,R\,x`$ by $`e`$, $`u\,R\,e'`$, $`z_2\,R\,x`$ and $`z_2\,R\,e'`$ by (7).
* $`j=0`$, $`S(u)=\{3,0\}`$, $`S(w)=\{0,2\}`$. The disjoint sets $`N(u)`$ and $`N(w)`$ are contained in $`Y_3\cup Y_0\cup Y_2`$ up to null sets, so $`y_1+y_4\le\frac13`$, and equality holds. So typical vertices of $`Y_0`$, in particular $`e`$ and $`e'`$, have neighbourhoods $`\approx Y_1\cup Y_4`$. Let $`z_2\in N(w)\cap Y_2^\circ`$ and $`w_4\in Y_4^\circ\cap N(e)\cap N(e')`$. The edges $`(w,z_2)`$ and $`(w_4,e)`$: $`w\,R\,w_4`$ by $`e'`$, $`w\,R\,e`$, $`z_2\,R\,w_4`$ and $`z_2\,R\,e`$ by (7).

In each case we have a contradiction. So $`f(u)-f(w)\in\{1,-1\}`$. $`\square`$

**Lemma 13.** There is at most one $`j`$ such that there are pure vertices of type $`j`$. If $`u`$ is pure of type $`j`$, then $`y_j=\frac13`$, no neighbour of $`u`$ is pure, and every neighbour $`w`$ of $`u`$ has $`f(w)\in\{j,j+2,j-2\}`$. Moreover $`u`$ does not have neighbours $`w,w'`$ with $`f(w)=j+2`$ and $`f(w')=j-2`$.

*Proof.* By property 2, $`y_1`$ and $`y_3`$ are less than $`\frac13`$, and $`y_0=\frac13-m`$, $`y_2=\frac13+m-y_4`$, $`y_4\le\frac13`$. So $`y_j\geq \frac13`$ is possible only in these cases:

* $`j=0`$ and $`m=0`$;
* $`j=2`$ and $`y_4\le m`$, so $`y_4=y_3=m`$, $`y_2=\frac13`$, $`y_0=y_1=\frac13-m`$, and $`m=y_3>0`$;
* $`j=4`$ and $`y_4=\frac13`$, so $`y_2=m>0`$ and $`y_0=\frac13-m`$.

Two of these cases together give $`y_4=0`$, $`y_2=0`$ or $`y_0=0`$, which is impossible. In each case $`y_j=\frac13`$, and $`N(u)\approx Y_j`$. Two adjacent pure vertices would have disjoint neighbourhoods $`\approx Y_j`$, which is impossible. Let $`w`$ be a neighbour of $`u`$. If $`j\in S(w)`$, then $`S(w)=\{j,j\pm2\}`$, and as $`N(w)\cap N(u)=\emptyset`$, $`N(w)\subseteq^*Y_{j+2}`$ or $`N(w)\subseteq^*Y_{j-2}`$. But in the three cases we have $`y_{j\pm2}<\frac13`$: for $`j=0`$ these are $`y_2=\frac13-y_4`$ and $`y_3`$; for $`j=2`$ they are $`y_4=m<\frac13`$ and $`y_0=\frac13-m`$ with $`m>0`$; for $`j=4`$ they are $`y_1`$ and $`y_2=m<\frac13`$. So $`j\notin S(w)`$ and $`f(w)\ne j\pm1`$.

Now let $`w,w'\in N(u)`$ with $`f(w)=j+2`$ and $`f(w')=j-2`$, so $`S(w)=\{j+1,j-2\}`$ and $`S(w')=\{j+2,j-1\}`$. In each of the three cases $`y_{j+1}+y_{j-2}=\frac13`$ and $`y_{j+2}+y_{j-1}=\frac13`$:

* $`j=0`$: $`y_1+y_3=\frac13`$, $`y_2+y_4=\frac13+m=\frac13`$;
* $`j=2`$: $`y_3+y_0=m+\frac13-m`$, $`y_4+y_1=m+\frac13-m`$;
* $`j=4`$: $`y_0+y_2=\frac13-m+m`$, $`y_1+y_3=\frac13`$.

So $`N(w)\approx Y_{j+1}\cup Y_{j-2}`$ and $`N(w')\approx Y_{j+2}\cup Y_{j-1}`$. Take $`x\in Y_j^\circ`$, and then $`z\in Y_{j+1}^\circ\cap N(x)\cap N(w)`$ and $`z'\in Y_{j-1}^\circ\cap N(x)\cap N(w')`$, which exist by property 3. In (E) for $`(w,z)`$ and $`(w',z')`$ all pairs are linked: $`w\,R\,w'`$ by $`u`$, $`z\,R\,z'`$ by $`x`$, $`w\,R\,z'`$ by a neighbour of $`z'`$ in $`Y_{j-2}`$, $`z\,R\,w'`$ by a neighbour of $`z`$ in $`Y_{j+2}`$. This is a contradiction. $`\square`$

*End of the proof of Theorem 2.* Let $`j`$ be the only type of pure vertices, if there are any. For a pure vertex $`u`$ put $`f(u)=j+1`$ if $`u`$ has a neighbour $`w`$ with $`f(w)=j+2`$, and $`f(u)=j-1`$ otherwise. By Lemma 12, $`f`$ maps edges between mixed vertices to edges of $`C_5`$. Let $`u`$ be pure and $`w\in N(u)`$. By Lemma 13, $`w`$ is mixed and $`f(w)\in\{j,j+2,j-2\}`$. If $`f(w)=j`$, both possible colours of $`u`$ are fine. If $`f(w)=j+2`$, then $`f(u)=j+1`$. If $`f(w)=j-2`$, then $`u`$ has no neighbour of colour $`j+2`$, so $`f(u)=j-1`$. So $`f`$ is a homomorphism from $`G_k`$ to $`C_5`$ for all large $`k`$, against the choice of $`G_k`$. Together with Section 8 and Lemma 10 this proves Theorem 2. $`\square`$

## 10. Remarks

* The constant $`c`$ in Theorem 2 comes from a limit argument, and we did not compute a value for it.
* $`H_8`$ is not $`C_5`$-colourable (Section 1), so it is also an example of a graph without a homomorphism to $`C_5`$ whose polynomial removal threshold is larger than $`\frac15`$. Whether this holds for every graph without a homomorphism to $`C_5`$ is the second question in Section 6 of the paper by Gishboliner, Jin and Sudakov. It is not answered here.
* The exact value of $`\delta_{\mathrm{poly}}(H_8)`$ is not determined here.
