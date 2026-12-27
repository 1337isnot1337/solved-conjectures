# Free minimal spanning forests on graphs roughly isometric to trees: bounded degree and Cayley graphs

## Results

Give the edges of an infinite, connected, locally finite graph $`G`$ independent uniform labels $`U(e)\in[0,1]`$. The free minimal spanning forest $`F(G)`$ contains $`e`$ exactly when no finite path between the endpoints of $`e`$ has all its labels below $`U(e)`$. Write $`G[p]`$ for the graph with the edges of label at most $`p`$, and $`x\sim_p y`$ when $`x`$ and $`y`$ are joined in $`G[p]`$.

**Theorem A.** There is a graph of maximum degree 34, roughly isometric to the rooted tree in which every vertex has 64 children, whose free minimal spanning forest almost surely has infinitely many components.

**Theorem B.** Let $`m=100`$ and let $`N`$ be large enough. Put $`H=A_1*\dots*A_m`$ with every $`A_i`$ cyclic of order $`N`$, let $`\Gamma=\{1,c\}\times H`$ with $`c^2=1`$, and take the generating set $`S=\bigcup_i(\{1,c\}\times A_i)\setminus\{1\}`$. The group $`\Gamma`$ is virtually free, and the free minimal spanning forest of its Cayley graph for $`S`$ almost surely has infinitely many components.

Question 11.37 of Lyons and Peres asks whether the free minimal spanning forest of a graph roughly isometric to a tree is almost surely a tree. It has two versions.

* **As worded**, with no bound on the degrees, Yitzchak Shmalo answered it with no on 6 December 2026. The examples there are roughly isometric to a ray and have unbounded degrees.
* **For graphs of bounded degree**, Shmalo proved that the answer is yes when the tree has branching number one, and in some further cases. The general case stayed open, and so did the question whether a Cayley graph of a virtually free group can have a disconnected forest.

Theorem A answers the bounded-degree version with no, and Theorem B gives such a Cayley graph. After these proofs were written we found that both answers also follow quickly from known theorems of Thom and Gaboriau. The [landing page](README.md) gives that short proof, and this file is kept for its elementary argument.

## 1. Two general facts

**Lemma 1.** Let $`x,y`$ be vertices and $`p^*\in(0,1)`$. Suppose $`x\not\sim_{p^*}y`$ but $`x\sim_p y`$ for every $`p\gt p^*`$. Then, for distinct labels, $`x`$ and $`y`$ lie in different components of $`F(G)`$.

*Proof.* Suppose a path $`P`$ in $`F(G)`$ joins them, and let $`e`$ be its edge of largest label, $`U(e)=M`$. Since $`x\not\sim_{p^*}y`$, we have $`M\gt p^*`$. Choose $`p`$ with $`p^*\lt p\lt M`$ and a path $`P'`$ from $`x`$ to $`y`$ with labels at most $`p`$. Then $`P\setminus e`$ together with $`P'`$ joins the endpoints of $`e`$ using labels below $`M`$. So $`e\notin F(G)`$, a contradiction. ∎

**Lemma 2.** For $`p\in[0,1]`$ let $`\psi_p:[0,1]\to[0,1]`$ be nondecreasing, and jointly continuous in $`(p,a)`$. Suppose that $`\psi_p(a)`$ is strictly increasing in $`p`$ for each $`a\in(0,1)`$. By continuity it is nondecreasing in $`p`$ for $`a\in\{0,1\}`$. Let $`\alpha(p)=\lim_k\psi_p^{k}(0)`$, and suppose $`\alpha(0)=0`$ and $`\alpha(1)=1`$. If there are $`p_0\in(0,1)`$ and $`0\lt a_1\lt a_2\lt 1`$ with

```math
\psi_{p_0}(a_1)\lt a_1,\qquad \psi_{p_0}(a_2)\gt a_2,
```

then there is $`p^*\in[0,1)`$ with $`\lim_{p\downarrow p^*}\alpha(p)\gt \alpha(p^*)`$.

*Proof.* The iterates $`\psi_p^k(0)`$ increase with $`k`$, are continuous in $`p`$ and are nondecreasing in $`p`$. So $`\alpha`$ is nondecreasing, $`\psi_p(\alpha(p))=\alpha(p)`$, and $`\alpha`$ is left-continuous, being a supremum of continuous nondecreasing functions. If $`\alpha`$ had no jump from the right, it would be continuous, and there would be $`p_1,p_2`$ with $`\alpha(p_1)=a_1`$ and $`\alpha(p_2)=a_2`$. By monotonicity $`p_1\lt p_2`$. From $`\psi_{p_1}(a_1)=a_1\gt \psi_{p_0}(a_1)`$ we get $`p_1\gt p_0`$. From $`\psi_{p_2}(a_2)=a_2\lt \psi_{p_0}(a_2)`$ we get $`p_2\lt p_0`$. This contradicts $`p_1\lt p_2`$. ∎

## 2. Theorem A

**The graph.** Build $`G`$ with two terminals $`u,v`$ as follows. Join $`u`$ and $`v`$ by a direct path of length 4. Add 32 chains from $`u`$ to $`v`$. A chain is

```math
u - s_1\;[\text{copy}]\;t_1 - s_2\;[\text{copy}]\;t_2 - v,
```

where the dashes are single edges and each bracket is a new copy of the whole graph with terminals $`s_i,t_i`$. Formally $`G`$ is the increasing union of $`G_0\subset G_1\subset\cdots`$, where $`G_0`$ is the direct path and $`G_{k+1}`$ uses copies of $`G_k`$. A terminal has one edge on its direct path, 32 edges into chains and at most one edge from outside its copy. So the maximum degree is 34.

**Rough isometry.** Every vertex lies on the direct path of exactly one copy. Send it to that copy, viewed as a node of the tree in which the children of a copy are its $`2\cdot32=64`$ subcopies. Adjacent vertices go to nodes at distance at most 2. Each fibre has diameter at most 4, and for a node and any of its children some edge of $`G`$ joins the two fibres. So distances in $`G`$ are at most $`5d+4`$ when the images are at distance $`d`$, and the map is a rough isometry onto the tree.

**The recursion.** Let $`\alpha(p)=P(u\sim_pv)`$. A simple path from $`u`$ to $`v`$ is the direct path or runs along one chain. The parts are edge-disjoint, so with

```math
\psi_p(a)=1-(1-p^4)(1-p^3a^2)^{32}
```

the probability of a connection inside $`G_k`$ is $`\psi_p^{k+1}(0)`$. Paths are finite, so $`\alpha(p)=\lim_k\psi_p^k(0)`$. Clearly $`\alpha(0)=0`$ and $`\alpha(1)=1`$.

At $`p_0=1/2`$ the union bound gives $`\psi_{p_0}(1/8)\lt \tfrac1{16}+32\cdot\tfrac18\cdot\tfrac1{64}=\tfrac18`$. Also $`\psi_{p_0}(1/2)\gt 1-(1-\tfrac1{32})^{32}\gt 1-e^{-1}\gt \tfrac12`$. Lemma 2 gives $`p^\ast`$ with $`\delta:=\lim_{p\downarrow p^\ast}\alpha(p)-\alpha(p^\ast)\gt 0`$. Since $`\alpha(p)\le P(\text{some edge at }u\text{ is open})\le33p`$, we have $`p^*\gt 0`$.

**Conclusion.** For a copy $`Q`$ with terminals $`s,t`$, let $`E_Q`$ be the event that $`s\not\sim_{p^*}t`$ inside $`Q`$ and $`s\sim_pt`$ inside $`Q`$ for all $`p\gt p^*`$. By monotonicity $`P(E_Q)=\delta`$.

Fix $`j\ge1`$ and let $`Q`$ be a copy other than $`G`$ itself, with terminals $`s,t`$. Choose one chain of $`Q`$, then one chain in each of its two subcopies, and so on for $`j`$ stages. The chosen copies at the last stage are $`Q_1,\dots,Q_{2^j}`$, numbered in their order from $`s`$ to $`t`$, and $`Q_l`$ has terminals $`s_l,t_l`$. Let $`D_Q`$ be the event that

* the edge from $`s`$ to the outside of $`Q`$ has label above $`p^*`$,
* all three single edges of every chosen chain have labels below $`p^*`$,
* for every copy in which a chain was chosen, neither the direct path nor any of the other 31 chains joins its terminals at level $`p^*`$,
* $`E_{Q_l}`$ holds for every $`l`$.

These are finitely many independent events. Each has positive probability, because $`p^*\in(0,1)`$ and $`\alpha(p^*)\lt 1`$. So $`P(D_Q)\gt 0`$, and it does not depend on $`Q`$.

Assume $`D_Q`$ and let $`i\lt i'`$. For $`p\gt p^*`$ we have $`s_i\sim_ps_{i'}`$, since every $`Q_l`$ joins its terminals at level $`p`$ and consecutive copies are joined by chosen edges. We claim that $`s_i\not\sim_{p^*}s_{i'}`$. Let $`W`$ be the set of terminals of all copies chosen at any stage, including $`Q`$. Cut a path of $`G[p^*]`$ between two vertices of $`W`$ at its visits to $`W`$. Each segment is a chosen edge, or lies in one $`Q_l`$, or lies in a direct path or an unchosen chain of a chosen copy, or lies outside $`Q`$. A segment of the second or third kind returns to the terminal where it started, by the definition of $`D_Q`$. So does a segment outside $`Q`$, because the outside edge at $`s`$ is closed. Hence two vertices of $`W`$ are joined in $`G[p^*]`$ only if chosen edges join them. The chosen edges form disjoint paths, one before $`s_1`$, one from each $`t_l`$ to $`s_{l+1}`$, and one after $`t_{2^j}`$. The vertices $`s_i`$ and $`s_{i'}`$ lie on different ones. This proves the claim.

So Lemma 1 puts $`s_1,\dots,s_{2^j}`$ in $`2^j`$ different components. Let $`R_0=G`$, let $`R_{k+1}`$ be the first copy in the first chain of $`R_k`$, and let $`Q^{(k)}`$ be the first copy in the second chain of $`R_k`$. The copies $`Q^{(k)}`$ are pairwise disjoint and have distinct outside edges at $`s`$. So the events $`D_{Q^{(k)}}`$ are independent with equal positive probability, and almost surely one occurs. As $`j`$ is arbitrary, $`F(G)`$ almost surely has infinitely many components. ∎

## 3. Theorem B

**Structure of the graph.** Write $`\bar h=\{h,ch\}`$ for $`h\in H`$ and call it a fibre. For $`h\in H`$ and $`i\le m`$, the vertices $`\{1,c\}\times hA_i`$ span a complete graph on $`n=2N`$ vertices, called a block. Every edge of the Cayley graph $`G`$ lies in a block. A fibre lies in exactly $`m`$ blocks, and its edge $`\{h,ch\}`$ belongs to all of them. Any other edge lies in one block. The graph whose nodes are the fibres and the blocks, joined when one contains the other, is the Bass–Serre tree of the free product $`H`$. So deleting a fibre separates its $`m`$ blocks from each other. Contracting blocks shows that $`G`$ is roughly isometric to this tree. The group $`H`$ is a free product of finite groups, so $`H`$ and $`\Gamma`$ are virtually free.

For a fibre $`\bar h`$ and a block $`B`$ containing it, let the branch $`G(h,B)`$ be the part of $`G`$ on the side of $`B`$, including $`\bar h`$ but without the edge $`\{h,ch\}`$. All branches are isomorphic. Let $`\alpha(p)`$ be the probability that $`h\sim_pch`$ inside the branch.

**The recursion.** Let $`\Phi_p(\beta)`$ be the probability that the two vertices $`u,u'`$ of a root fibre are joined in the following random graph on a block. Edges between different fibres are present with probability $`p`$, the edges of the $`N-1`$ other fibres are present with probability $`\beta`$, and the root edge $`uu'`$ is absent. All choices are independent. Each other fibre $`\bar g`$ in $`B`$ is joined outside $`B`$ by its own edge or through its $`m-1`$ other branches. These use disjoint sets of edges. Hence, with

```math
\psi_p(a)=\Phi_p\bigl(1-(1-p)(1-a)^{m-1}\bigr),
```

the probability of a connection that uses only blocks up to depth $`k`$ is $`\psi_p^k(0)`$, and $`\alpha(p)=\lim_k\psi_p^k(0)`$. The function $`\psi_p(a)`$ is a polynomial in $`p`$ and $`a`$, nondecreasing in $`a`$, and strictly increasing in $`p`$ for $`a\in(0,1)`$. Also $`\alpha(0)=0`$ and $`\alpha(1)=1`$.

**Lemma 3 (small $`\beta`$).** If $`r=np(1+\beta)\lt 1`$, then $`\Phi_p(\beta)\le p\,r/(1-r)`$.

*Proof.* A simple path from $`u`$ to $`u'`$ never uses two fibre edges in a row, and it neither starts nor ends with a fibre edge, since the root edge is absent. Suppose it uses $`k`$ edges between different fibres. Then $`k\ge2`$. The path is determined by the far ends of the first $`k-1`$ of these edges and by whether each is followed by a fibre edge. So the expected number of such open paths is at most $`\sum_{k\ge2}n^{k-1}(1+\beta)^{k-1}p^k=p\,r/(1-r)`$. ∎

**The point $`p_0`$.** Put $`p_0=\frac{3}{4n}`$, $`a_1=\frac3n`$, $`a_2=\frac1{20}`$, and assume $`n\ge45m`$.

*Low.* For $`a=a_1`$ the value of $`\beta`$ is at most $`p_0+(m-1)a_1\lt \frac{3m}n\le\frac1{15}`$. So $`r\lt \frac34\cdot\frac{16}{15}=\frac45`$, and Lemma 3 gives $`\psi_{p_0}(a_1)\lt \frac3{4n}\cdot4=a_1`$.

*High.* For $`a=a_2`$ we have $`\beta\ge1-0.95^{99}\gt 0.993`$. Call a non-root fibre good if its edge is present. With probability tending to 1 as $`N\to\infty`$ there are at least $`0.99N`$ good fibres. Join two good fibres when at least one of the four edges between them is present. This has probability $`1-(1-p_0)^4=\frac{3+o(1)}{2N}`$, independently for different pairs. So the good fibres contain an Erdős–Rényi graph on $`\lceil0.99N\rceil`$ vertices with mean degree tending to $`1.485`$. Its largest component has, with probability tending to 1, a proportion of vertices close to the positive root $`\zeta`$ of $`\zeta=1-e^{-1.485\zeta}`$. Since $`1-e^{-1.485\cdot0.55}\gt 0.55`$, we have $`\zeta\gt 0.55`$. So some component consists of at least $`0.544N`$ good fibres, which is at least $`1.088N`$ vertices, all joined to each other in the block. The edges from $`u`$ and from $`u'`$ to these vertices are independent of the component and of each other. Therefore

```math
\liminf_{N\to\infty}\psi_{p_0}(a_2)\ \ge\ \bigl(1-e^{-\frac34\cdot\frac{1.088}{2}}\bigr)^2\gt 0.11\gt a_2 .
```

So for all large $`N`$ Lemma 2 applies and gives $`p^\ast`$ with $`\delta=\lim_{p\downarrow p^\ast}\alpha(p)-\alpha(p^\ast)\gt 0`$. As before $`\alpha(p)\le|S|\,p`$, so $`p^*\gt 0`$.

**The forest is disconnected.** Fix $`h`$. Let $`D`$ be the event that in one fixed branch at $`\bar h`$ we have $`h\not\sim_{p^\ast}ch`$ but $`h\sim_pch`$ for all $`p\gt p^\ast`$, that in the other $`m-1`$ branches $`h\not\sim_{p^\ast}ch`$, and that $`U(\{h,ch\})\gt p^\ast`$. A simple path from $`h`$ to $`ch`$ is the edge $`\{h,ch\}`$ or stays in one branch. The conditions concern disjoint sets of edges, so

```math
P(D)=\delta\,(1-\alpha(p^*))^{m-1}(1-p^*)\gt 0 .
```

On $`D`$, Lemma 1 puts $`h`$ and $`ch`$ in different components of $`F(G)`$. The number of components of $`F(G)`$ is invariant under $`\Gamma`$, and independent labels are ergodic under the infinite group $`\Gamma`$. So this number is almost surely a constant $`\kappa\ge2`$.

**There are infinitely many components.** Suppose $`\kappa\lt \infty`$. For a component $`C`$ let $`\mathcal T_C`$ be the set of fibres that $`C`$ meets. Any fibre between two fibres of $`\mathcal T_C`$ in the tree of fibres and blocks separates them in $`G`$. As $`C`$ is connected, it meets this fibre too. So $`\mathcal T_C`$, together with the blocks between its fibres, forms a subtree. If $`\bar h\notin\mathcal T_C`$, then all fibres of $`\mathcal T_C`$ nearest to $`\bar h`$ lie in one block, the last block on the path from $`\bar h`$ to the subtree.

*Some component misses a fibre.* Otherwise every fibre meets all $`\kappa`$ components, so $`\kappa=2`$ and no fibre lies in one component. But with positive probability the edge $`\{h,ch\}`$ has the smallest label among all edges at $`h`$, and then it belongs to $`F(G)`$. This is a contradiction. So with positive probability, hence almost surely by ergodicity, some component misses a fibre.

*Mass transport.* Let every $`h\in H`$ send, for each component $`C`$ with $`\bar h\notin\mathcal T_C`$, a total mass of 1, divided equally among the fibres of $`\mathcal T_C`$ in this last block. The rule is invariant under $`H`$, and the expected mass sent is at most $`\kappa`$. Now suppose that $`C`$ misses some fibre. Then the last block $`B`$ on the path from this fibre to $`\mathcal T_C`$ is a block that contains a fibre of $`\mathcal T_C`$ and a fibre $`\bar g\notin\mathcal T_C`$, the one before $`B`$ on this path. The part of $`G`$ on the other side of $`\bar g`$ from $`B`$ contains no vertex of $`C`$. It contains infinitely many fibres, and each of them sends a total mass of 1 to the at most $`N`$ fibres of $`B`$ in $`\mathcal T_C`$. So with positive probability some fibre receives infinite mass, and the expected mass received is infinite. This contradicts the mass-transport principle on $`H`$. Hence $`\kappa=\infty`$. ∎

## 4. Remarks

1. **What was known at $`p_u=1`$.** The graph of Theorem B has more than one end, so $`p_u=1`$ (Lyons–Peres, Exercise 7.9(b)). Lyons and Peres already ask in Exercise 11.30 for a Cayley graph with $`p_u=1`$ whose free minimal spanning forest is not a tree. So such graphs were known, and Conjecture 6.9 in the 2006 paper was already known to need the hypothesis $`p_u\lt 1`$ that Conjecture 11.18 of the book includes. Theorem B says nothing about that conjecture. The examples of Cayley graphs described in Chapter 11 of the book come from groups with no invariant random spanning tree. Virtually free groups do have such trees. This is a standard fact that the proof does not use.
2. **Two-point function.** The probability that $`h`$ and $`ch`$ are joined in $`G[p]`$ jumps at a point $`p^*\lt p_u=1`$.
3. **Not claimed.** The proof gives no explicit $`N`$ for Theorem B. It does not decide whether the answer depends on the generating set of $`\Gamma`$. For the free group on two generators it does, by the short proof on the [landing page](README.md).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, edition of 19 August 2026, Question 11.37, Conjecture 11.18 and Exercises 7.9 and 11.30, <https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf>.
* R. Lyons, Y. Peres and O. Schramm, *Minimal spanning forests*, Ann. Probab. 34 (2006), 1665–1692, Conjecture 6.9, <https://arxiv.org/abs/math/0412263v5>.
* Y. Shmalo, *Free minimal spanning forests on graphs roughly isometric to trees: no as worded, yes for bounded degree and branching number one*, first version 6 December 2026, <https://zenodo.org/records/24884840>, second version 11 December 2026, <https://zenodo.org/records/25076999>.
* G. Pete and Á. Timár, *The free uniform spanning forest is disconnected in some virtually free groups, depending on the generator set*, Ann. Probab. 50 (2022), <https://arxiv.org/abs/2006.06387>.
