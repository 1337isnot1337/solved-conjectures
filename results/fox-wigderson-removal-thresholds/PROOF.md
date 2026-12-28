# Which orders can the chromatic, homomorphism and removal thresholds take?

## Statement

Fox and Wigderson ([*Minimum degree and the graph removal lemma*, Conjecture 4.9](https://arxiv.org/pdf/2105.09194#page=15)) made two assertions. The first is that some graph $`H`$ has four distinct values $`\delta_\chi(H),\delta_{\rm hom}(H),\delta_{\text{lin-rem}}(H),\delta_{\text{poly-rem}}(H)`$. The second reads:

> More generally, the numbers δ_χ(H), δ_hom(H), δ_lin-rem(H), δ_poly-rem(H) may appear in any order in [0, 1], subject to the constraints δ_χ(H) ≤ δ_hom(H) and δ_poly-rem(H) ≤ δ_lin-rem(H).

The first assertion was proved by [Wang, Wang and Xu](https://arxiv.org/abs/2609.20237), with odd cycles of length at least five. The second is false.

**Theorem 1.** Every graph $`H`$ satisfies $`\delta_\chi(H)\le\delta_{\text{lin-rem}}(H)`$.

So the order $`\delta_{\text{poly-rem}}<\delta_{\text{lin-rem}}<\delta_\chi<\delta_{\rm hom}`$ never occurs. The two constraints leave six strict orders. The next theorem shows that Theorem 1 gives the only further restriction on them.

**Theorem 2.** Each of the other five strict orders occurs.

## Definitions and results used

All graphs are finite and simple. A graph is $`H`$-free if it has no subgraph isomorphic to $`H`$, induced or not.

**Removal thresholds** ([Definition 1.4](https://arxiv.org/pdf/2105.09194#page=3)). Let $`h=|V(H)|`$. Write $`\delta(\varepsilon,H;\gamma)`$ for the largest $`\delta`$ such that every $`n`$-vertex graph with minimum degree at least $`\gamma n`$ and at most $`\delta n^h`$ copies of $`H`$ can be made $`H`$-free by deleting at most $`\varepsilon n^2`$ edges. Then $`\delta_{\text{lin-rem}}(H)`$ is the infimum of the $`\gamma\in[0,1]`$ for which some $`\mu>0`$ has $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon`$ for all $`\varepsilon\in(0,1)`$. For $`\delta_{\text{poly-rem}}(H)`$ replace $`\mu\varepsilon`$ by $`\mu\varepsilon^{1/\mu}`$.

**Chromatic and homomorphism thresholds** ([Definition 4.7](https://arxiv.org/pdf/2105.09194#page=14)). Let $`\mathcal G(H,\gamma)`$ be the set of all $`H`$-free graphs $`G`$ with minimum degree at least $`\gamma|V(G)|`$. Then $`\delta_\chi(H)`$ is the infimum of the $`\gamma`$ for which $`\chi`$ is bounded on $`\mathcal G(H,\gamma)`$. And $`\delta_{\rm hom}(H)`$ is the infimum of the $`\gamma`$ for which one $`H`$-free graph $`G_0`$ receives a homomorphism from every member of $`\mathcal G(H,\gamma)`$.

In all four cases the set of admissible $`\gamma`$ is closed upwards.

**Near-acyclic graphs** ([Allen, Böttcher, Griffiths, Kohayakawa and Morris](https://arxiv.org/pdf/1108.1746#page=3)). A graph $`H`$ is *near-acyclic* if $`\chi(H)=3`$ and $`V(H)`$ splits into an independent set $`S`$ and a set $`F`$ inducing a forest, such that every odd cycle of $`H`$ meets $`S`$ in at least two vertices. It is *$`r`$-near-acyclic* if $`\chi(H)=r\ge3`$ and deleting some $`r-3`$ independent sets leaves a near-acyclic graph. The decomposition family $`\mathcal M(H)`$ consists of the bipartite graphs obtained from $`H`$ by deleting $`r-2`$ colour classes of a proper $`r`$-colouring.

**Theorem A** ([the same paper, Theorem 2](https://arxiv.org/pdf/1108.1746#page=3)). Let $`\chi(H)=r\ge3`$. Then

```math
\delta_\chi(H)=\begin{cases}
\frac{r-3}{r-2}&\text{if }H\text{ is }r\text{-near-acyclic},\\[2pt]
\frac{2r-5}{2r-3}&\text{if }H\text{ is not }r\text{-near-acyclic and }\mathcal M(H)\text{ contains a forest},\\[2pt]
\frac{r-2}{r-1}&\text{if }\mathcal M(H)\text{ contains no forest}.
\end{cases}
```

A *critical edge* of $`H`$ is an edge $`e`$ with $`\chi(H-e)<\chi(H)`$.

**Theorem B** ([Gishboliner, Jin and Sudakov, Lemma 3.2](https://arxiv.org/pdf/2301.13789#page=4)). Let $`\chi(H)=r\ge3`$. Then $`\frac{3r-8}{3r-5}\le\delta_{\text{lin-rem}}(H)\le\frac{r-2}{r-1}`$, and $`\delta_{\text{lin-rem}}(H)=\frac{r-2}{r-1}`$ if $`H`$ has no critical edge.

**Theorem C** ([the same paper, Theorem 1.3](https://arxiv.org/pdf/2301.13789#page=2)). Let $`\chi(H)=3`$. Then $`\delta_{\text{lin-rem}}(H)`$ is $`\frac12`$ if $`H`$ has no critical edge, $`\frac13`$ if it has a critical edge and a triangle, and $`\frac14`$ if it has a critical edge and no triangle.

**Theorem D** ([the same paper, Theorem 1.2](https://arxiv.org/pdf/2301.13789#page=1)). $`\delta_{\text{poly-rem}}(C_{2k+1})=\frac1{2k+1}`$.

**Theorem E** ([Fox and Wigderson, Proposition 4.1](https://arxiv.org/pdf/2105.09194#page=11)). If $`H_1`$ is a subgraph of $`H_2`$ and there is a homomorphism $`H_2\to H_1`$, then $`\delta_{\text{poly-rem}}(H_1)=\delta_{\text{poly-rem}}(H_2)`$.

## Proof of Theorem 1

Let $`r=\chi(H)`$. If $`r\le2`$, then $`H\subseteq K_{h,h}`$. For $`\gamma>0`$ the Kővári–Sós–Turán theorem bounds the order of every graph in $`\mathcal G(H,\gamma)`$, so $`\delta_\chi(H)=0`$. Let $`r\ge3`$. Theorem A leaves three cases.

**Case 1: $`\delta_\chi(H)=\frac{r-2}{r-1}`$.** Then $`\mathcal M(H)`$ contains no forest. Suppose $`uv`$ is a critical edge. In a proper $`(r-1)`$-colouring of $`H-uv`$ the vertices $`u,v`$ have the same colour. Give $`u`$ a new colour. In the resulting proper $`r`$-colouring of $`H`$, the class $`\{u\}`$ and the class of $`v`$ induce a graph whose only edge is $`uv`$. This is a forest in $`\mathcal M(H)`$, a contradiction. So $`H`$ has no critical edge, and Theorem B gives $`\delta_{\text{lin-rem}}(H)=\frac{r-2}{r-1}`$.

**Case 2: $`\delta_\chi(H)=\frac{r-3}{r-2}`$.** By Theorem B it is enough that $`\frac{3r-8}{3r-5}>\frac{r-3}{r-2}`$. This holds because $`(3r-8)(r-2)-(r-3)(3r-5)=1`$.

**Case 3: $`\delta_\chi(H)=\frac{2r-5}{2r-3}`$.** Then $`H`$ is not $`r`$-near-acyclic, and the following proposition applies.

**Proposition 3.** Let $`\chi(H)=r\ge3`$. If $`H`$ is not $`r`$-near-acyclic, then $`\delta_{\text{lin-rem}}(H)\ge\frac{2r-5}{2r-3}`$.

*Proof.* Fix $`\gamma<\lambda:=\frac{2r-5}{2r-3}`$. Take a rational number $`\omega\in(0,1]`$ with $`\lambda\ge\gamma(1+r\omega)`$. Let $`n`$ be large and divisible by $`2r-3`$, with $`\omega n`$ an integer. We build a graph $`G`$ on $`N=(1+r\omega)n`$ vertices.

*Dense part $`D`$.* Take disjoint independent sets $`I_1,\dots,I_{r-3}`$ of size $`\frac{2n}{2r-3}`$ and $`V_1,V_2,V_3`$ of size $`\frac n{2r-3}`$. Together they have $`n`$ vertices. Join each $`I_j`$ completely to the rest of $`D`$. Join $`V_2`$ completely to $`V_1`$ and to $`V_3`$. There are no edges between $`V_1`$ and $`V_3`$.

*Small part $`W`$.* Take disjoint independent sets $`U_1,\dots,U_{r-3},W_1,W_2,W_3`$ of size $`\omega n`$, and join every two of them completely.

*Edges between them.* Join $`U_j`$ completely to $`D\setminus I_j`$. Join $`W_i`$ completely to $`I_1\cup\dots\cup I_{r-3}\cup V_i`$.

**Minimum degree.** Every vertex has at least $`\lambda n`$ neighbours in $`D`$. A vertex of $`I_j`$ or $`U_j`$ misses only $`I_j`$ in $`D`$, which has size $`\frac{2n}{2r-3}`$. A vertex of $`V_1`$ or $`V_3`$ misses only $`V_1\cup V_3`$. A vertex of $`V_2`$ misses only $`V_2`$. A vertex of $`W_i`$ misses only the two sets $`V_k`$ with $`k\ne i`$. So $`G`$ has minimum degree at least $`\lambda n\ge\gamma N`$.

**Every copy of $`H`$ in $`G`$ has at least three vertices in $`W`$.** Consider the partition of $`D\cup W`$ into the $`r-1`$ classes

```math
I_j\cup U_j\quad(1\le j\le r-3),\qquad V_1\cup V_3\cup W_2,\qquad V_2\cup W_1\cup W_3 .
```

The only edges inside a class are those between $`W_1`$ and $`W_3`$. So any subgraph of $`G`$ that avoids $`W_1`$ or avoids $`W_3`$ is $`(r-1)`$-colourable, and is not a copy of $`H`$. Suppose a copy of $`H`$ has at most two vertices in $`W`$. Then these are some $`x\in W_1`$ and $`y\in W_3`$. Delete from $`H`$ its $`r-3`$ independent sets $`V(H)\cap I_j`$. The remaining graph $`H'`$ lies on $`V_1\cup V_2\cup V_3\cup\{x,y\}`$. Put

```math
S=V(H')\cap(V_1\cup V_3),\qquad F=(V(H')\cap V_2)\cup\{x,y\}.
```

The set $`S`$ is independent. The set $`F`$ induces a graph with at most the one edge $`xy`$, because $`V_2`$ is independent and has no edges to $`W_1\cup W_3`$. So $`F`$ is a forest and $`\chi(H')\le3`$. Also $`\chi(H')\ge r-(r-3)=3`$. An odd cycle in $`H'`$ meets $`S`$, since $`F`$ is a forest. If it met $`S`$ in a single vertex $`s`$, the rest of the cycle would be a path in $`F`$ with at least two vertices, hence the edge $`xy`$, and $`s`$ would be adjacent to both $`x`$ and $`y`$. But a vertex of $`V_1`$ is not adjacent to $`y`$ and a vertex of $`V_3`$ is not adjacent to $`x`$. So every odd cycle meets $`S`$ at least twice, and $`H'`$ is near-acyclic. Then $`H`$ is $`r`$-near-acyclic, a contradiction.

**Few copies.** Therefore $`G`$ has at most $`C_1\omega^3N^h`$ copies of $`H`$, where $`C_1`$ depends only on $`H`$.

**Far from $`H`$-free.** The graph $`G[W]`$ is the complete $`r`$-partite graph with parts of size $`m=\omega n`$. By the Erdős–Stone theorem there is $`c>0`$, depending only on $`H`$, such that for all large $`m`$ every graph obtained from it by deleting at most $`cm^2`$ edges contains $`H`$. So at least $`c\omega^2n^2\ge c_1\omega^2N^2`$ edges must be deleted to make $`G`$ $`H`$-free, with $`c_1>0`$ depending only on $`H`$.

**Conclusion.** Put $`\varepsilon=c_1\omega^2/2`$. The graphs $`G`$ show $`\delta(\varepsilon,H;\gamma)\le C_1\omega^3=C_2\varepsilon^{3/2}`$, where $`C_2`$ depends only on $`H`$. This holds for all small $`\omega`$, so no $`\mu>0`$ satisfies $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon`$ for all $`\varepsilon`$. Hence $`\delta_{\text{lin-rem}}(H)\ge\gamma`$ for every $`\gamma<\lambda`$. $`\square`$

This proves Theorem 1. $`\square`$

## Proof of Theorem 2

By Theorem 1 the remaining strict orders are

1. $`\delta_\chi<\delta_{\rm hom}<\delta_{\text{poly-rem}}<\delta_{\text{lin-rem}}`$,
2. $`\delta_\chi<\delta_{\text{poly-rem}}<\delta_{\rm hom}<\delta_{\text{lin-rem}}`$,
3. $`\delta_\chi<\delta_{\text{poly-rem}}<\delta_{\text{lin-rem}}<\delta_{\rm hom}`$,
4. $`\delta_{\text{poly-rem}}<\delta_\chi<\delta_{\rm hom}<\delta_{\text{lin-rem}}`$,
5. $`\delta_{\text{poly-rem}}<\delta_\chi<\delta_{\text{lin-rem}}<\delta_{\rm hom}`$.

Wang, Wang and Xu already showed that $`C_5`$ has order 1. The examples below come from two graphs $`H_a`$ in which three thresholds are known. Adding a bipartite graph and isolated vertices keeps those three and moves $`\delta_{\rm hom}`$ to any chosen place above $`\delta_\chi`$.

### Moving the homomorphism threshold

**Lemma 4.** Let $`\chi(H_a)\ge3`$ and $`\delta_\chi(H_a)<x<y<1`$. For all large $`s`$, with $`t=s^3`$, there is $`m\ge1`$ such that the disjoint union $`H=H_a\cup K_{s,t}\cup mK_1`$ satisfies $`x\le\delta_{\rm hom}(H)\le y`$.

*Proof.* Let $`a=|V(H_a)|`$. Choose $`x<p<q<z<y`$. Let $`N=\lfloor tq^{-s}\rfloor`$ and let $`R`$ be the binomial random graph $`G(N,p)`$. All limits are for $`s\to\infty`$. Note that $`\log N=\Theta(s)`$. With probability tending to 1 the following three properties hold.

- $`R`$ has no $`K_{s,t}`$. The expected number of copies is at most $`N^s\left(eNp^s/t\right)^t\le N^s\left(e(p/q)^s\right)^t=\exp\left(O(s^2)+t-ts\log(q/p)\right)`$, which tends to 0 because $`t=s^3`$.
- $`R`$ has minimum degree at least $`xN`$, by Chernoff's bound, since $`N`$ grows exponentially in $`s`$.
- $`\chi(R)\ge N/(C\log N)`$, where $`C`$ depends only on $`p`$, because the independence number is $`O_p(\log N)`$.

Fix such an $`R`$. Let $`k=\lfloor N/(C\log N)\rfloor`$ and $`m=k-a-s-t`$. For large $`s`$ we have $`m\ge1`$. Then $`H`$ has exactly $`k`$ vertices, and

> (∗) a graph contains $`H`$ if and only if it has at least $`k`$ vertices and contains the disjoint union $`H_a\cup K_{s,t}`$.

*Lower bound.* Suppose an $`H`$-free graph $`G_0`$ receives a homomorphism from every member of $`\mathcal G(H,x)`$. The complete graph $`K_{k-1}`$ is in $`\mathcal G(H,x)`$ for large $`s`$, since it has fewer than $`k`$ vertices and minimum degree $`k-2\ge x(k-1)`$. So $`G_0`$ contains $`K_{k-1}`$. The graph $`R`$ is in $`\mathcal G(H,x)`$ as it has no $`K_{s,t}`$. So $`\chi(G_0)\ge\chi(R)\ge k`$, and $`G_0`$ has at least $`k`$ vertices. Since $`k-1\ge a+s+t`$, the subgraph $`K_{k-1}`$ contains $`H_a\cup K_{s,t}`$. By (∗), $`G_0`$ contains $`H`$, a contradiction. So $`\delta_{\rm hom}(H)\ge x`$.

*Upper bound.* We show that every $`G\in\mathcal G(H,y)`$ is $`(k-1)`$-colourable for large $`s`$. Then all these graphs have a homomorphism to $`K_{k-1}`$, which is $`H`$-free, and $`\delta_{\rm hom}(H)\le y`$. Let $`G`$ have $`g`$ vertices. If $`g\le k-1`$, this is clear. Let $`g\ge k`$. By (∗), $`G`$ does not contain $`H_a\cup K_{s,t}`$. If $`G`$ is $`H_a`$-free, then $`\chi(G)`$ is at most a constant $`C_0(H_a,y)`$, because $`y>\delta_\chi(H_a)`$, and this is at most $`k-1`$ for large $`s`$. Otherwise delete the vertices of one copy of $`H_a`$. The remaining graph has $`g'=g-a`$ vertices, no $`K_{s,t}`$, and minimum degree at least $`yg-a`$. Counting stars with $`s`$ leaves gives

```math
g'\binom{\lceil yg-a\rceil}{s}\le(t-1)\binom{g'}{s}.
```

Here $`g\ge k`$ is exponentially large in $`s`$, so for large $`s`$ each of the $`s`$ factors $`\frac{\lceil yg-a\rceil-i}{g'-i}`$ with $`0\le i<s`$ is at least $`z`$. Therefore $`g'\le tz^{-s}`$ and $`g\le tz^{-s}+a`$. But $`k=\Theta\left(tq^{-s}/s\right)`$ and $`z>q`$, so $`g<k`$ for large $`s`$, a contradiction. $`\square`$

**Lemma 5.** Let $`\chi(H_a)=3`$, let $`B`$ be a bipartite graph with vertex classes $`P,Q`$, and let $`H=H_a\cup B`$ be the disjoint union. Then $`H`$ and $`H_a`$ have the same $`\delta_\chi`$, $`\delta_{\text{poly-rem}}`$ and $`\delta_{\text{lin-rem}}`$.

*Proof.* For $`\delta_{\text{poly-rem}}`$ use Theorem E, since $`H_a\subseteq H\to H_a`$. For $`\delta_{\text{lin-rem}}`$ use Theorem C. The graphs $`H`$ and $`H_a`$ have the same triangles. An edge of $`B`$ is not critical in $`H`$, and an edge of $`H_a`$ is critical in $`H`$ exactly when it is critical in $`H_a`$. For $`\delta_\chi`$ use Theorem A. A partition of $`V(H_a)`$ into an independent set $`S`$ and a forest $`F`$ extends to $`H`$ by adding $`P`$ to $`S`$ and $`Q`$ to $`F`$, and this creates no new odd cycle. Conversely, a partition for $`H`$ restricts to one for $`H_a`$. So $`H`$ is near-acyclic exactly when $`H_a`$ is. For a graph of chromatic number three, the decomposition family contains a forest exactly when some independent set has a forest as its complement. The same extension and restriction apply. $`\square`$

### First base graph: the five-cycle

Theorems A, C and D give $`(\delta_\chi,\delta_{\text{poly-rem}},\delta_{\text{lin-rem}})(C_5)=(0,\frac15,\frac14)`$. Indeed $`C_5`$ is near-acyclic, with $`S`$ a pair of nonadjacent vertices, and each of its edges is critical. Apply Lemmas 4 and 5 with $`H_a=C_5`$ and $`[x,y]`$ inside $`(0,\frac15)`$, $`(\frac15,\frac14)`$ and $`(\frac14,1)`$. This gives orders 1, 2 and 3.

### Second base graph

**Lemma 6.** There is a graph $`H_b`$ with $`(\delta_{\text{poly-rem}},\delta_\chi,\delta_{\text{lin-rem}})(H_b)=(\frac15,\frac13,\frac12)`$.

*Proof.* Let $`T`$ be the path $`v_0v_1\cdots v_{29}`$, and let $`\varphi(v_i)=i\bmod5`$. Call $`i\bmod2`$ the parity of $`v_i`$. Each of the ten combinations of a value of $`\varphi`$ and a parity occurs exactly three times. For $`c\in\mathbb Z_5`$ let $`P_c=\varphi^{-1}(\{c-1,c+1\})`$. Call a set of three vertices of $`P_c`$ *mixed* if it contains both parities. For each $`c`$ and each mixed triple $`A\subset P_c`$ add two new vertices $`s_{c,A},s'_{c,A}`$, both adjacent to exactly the three vertices of $`A`$. Let $`H_0`$ be the resulting graph and let $`H_b`$ consist of two disjoint copies of $`H_0`$.

*Polynomial removal threshold.* The map $`\varphi`$ is a homomorphism $`T\to C_5`$. Mapping $`s_{c,A}`$ and $`s'_{c,A}`$ to $`c`$ extends it to $`H_0`$. The vertices $`v_0,v_3`$ lie in $`P_4`$ and have different parities, so some new vertex is adjacent to both. Together with $`v_0v_1v_2v_3`$ it forms a five-cycle. So $`C_5\subseteq H_b\to C_5`$, and Theorems D and E give $`\frac15`$. Also $`\chi(H_b)=3`$.

*Linear removal threshold.* Deleting one edge leaves a copy of $`H_0`$ intact, so $`H_b`$ has no critical edge. Theorem C gives $`\frac12`$.

*Chromatic threshold.* The new vertices form an independent set whose complement is a forest, so $`\mathcal M(H_b)`$ contains a forest. By Theorem A it remains to show that $`H_b`$ is not near-acyclic. It is enough to show this for $`H_0`$. Suppose $`V(H_0)=S\sqcup F`$ is a partition as in the definition.

(i) *No mixed triple $`A\subset P_c`$ has exactly one vertex in $`S`$.* Otherwise $`s_{c,A}`$ and $`s'_{c,A}`$ are adjacent to a vertex of $`S`$ and lie in $`F`$. With the two vertices of $`A\cap F`$ they form a four-cycle in $`F`$.

(ii) *For each $`c`$, either $`P_c\cap S=\varnothing`$ or $`|P_c\setminus S|\le1`$.* Suppose $`z\in P_c\cap S`$ and $`a,b\in P_c\setminus S`$ with $`a\ne b`$. By (i) the triple $`\{z,a,b\}`$ is not mixed. Take $`w\in P_c`$ of the other parity. If $`w\in S`$, the mixed triple $`\{w,a,b\}`$ contradicts (i). If $`w\notin S`$, the mixed triple $`\{z,a,w\}`$ contradicts (i).

(iii) Each class $`\varphi^{-1}(d)`$ has six vertices, so exactly one of these holds: it is disjoint from $`S`$, or it has at most one vertex outside $`S`$. By (ii) the classes of $`c-1`$ and $`c+1`$ are of the same kind. Since 2 generates $`\mathbb Z_5`$, all five classes are of the same kind.

(iv) If every class has at most one vertex outside $`S`$, then at most five vertices of $`T`$ lie outside $`S`$. The path $`T`$ has 15 disjoint edges, so $`S`$ contains both ends of some edge, a contradiction.

(v) If every class is disjoint from $`S`$, then $`T\subseteq F`$. Take a new vertex $`s=s_{c,A}`$, and let $`u,u'\in A`$ have different parities. The path in $`T`$ from $`u`$ to $`u'`$ has odd length. Together with $`s`$ it forms an odd cycle that meets $`S`$ in at most the vertex $`s`$, a contradiction.

So $`H_b`$ is not near-acyclic and $`\delta_\chi(H_b)=\frac13`$. $`\square`$

Apply Lemmas 4 and 5 with $`H_a=H_b`$ and $`[x,y]`$ inside $`(\frac13,\frac12)`$ and $`(\frac12,1)`$. This gives orders 4 and 5, and proves Theorem 2. $`\square`$

## Scope

- Theorem 1 holds for every graph $`H`$, connected or not. It alone refutes the second assertion of Conjecture 4.9.
- The examples in Theorem 2, except $`C_5`$ itself, are disconnected. The argument for $`\delta_{\rm hom}`$ uses the definition as Fox and Wigderson state it, where one target must serve all graphs in $`\mathcal G(H,\gamma)`$, including the small ones. Which orders occur for connected graphs is a separate question that is not settled here.
- For $`r\ge4`$ the exact value of $`\delta_{\text{lin-rem}}(H)`$ is [open in general](https://arxiv.org/pdf/2610.39759#page=19). Proposition 3 improves the lower bound $`\frac{3r-8}{3r-5}`$ to $`\frac{2r-5}{2r-3}`$ for graphs that are not $`r`$-near-acyclic.

## Finite checks

[check_small.py](check_small.py) tests two finite steps by exhaustion. They are not part of the proof.

- For $`r=3`$ and $`r=4`$ it goes through all graphs on at most seven vertices with chromatic number $`r`$. None of the 660 and 336 graphs that are not $`r`$-near-acyclic has a copy with at most two vertices in $`W`$. All 23 and 18 that are $`r`$-near-acyclic do.
- For the path $`T`$ in Lemma 6 it finds that the empty set is the only independent subset of $`V(T)`$ that satisfies (i).
