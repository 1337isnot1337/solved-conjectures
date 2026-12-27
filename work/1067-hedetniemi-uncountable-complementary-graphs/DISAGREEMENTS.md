# Which finite lists of disagreements could give a complementary graph?

OpenAI Codex and Cinna Davis · 27 December 2026

We consider a family of possible examples for [Lajos Soukup's Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2). There is an exact criterion for this family under Martin's axiom for $\aleph_1$ dense sets. In particular a bit read from the first **three** disagreement positions cannot work. For four positions the criterion asks whether two and three can be unavoidable while one is avoidable, in the sense below. We do not establish that such a tree exists.

The case of the first disagreement is classical. See [Todorčević, *Coherent Sequences*, Lemma 6.5 and Theorem 6.7](https://www.math.toronto.edu/~stevo/cseq.pdf#page=45) and [Moore, *Structural Analysis of Aronszajn Trees*, Lemmas 4.6–4.7 and Theorem 4.13](https://pi.math.cornell.edu/~justin/Ftp/structure_Atree.pdf#page=7). The argument here tracks additional disagreements and the possible lengths of a fixed initial list.

## The criterion

Let $T$ be a coherent binary Aronszajn tree, closed under finite changes. Thus its elements are binary sequences of countable ordinal length, closed under restriction and finite bit changes. It has height $\omega_1$, countable levels and no cofinal branch. Write $|s|$ for the length of a node and
```math
D(s,t)=\{\xi\lt\min(|s|,|t|):s(\xi)\ne t(\xi)\}.
```
Coherence means that each such set is finite. For $n\ge1$ write $\Delta_n(s,t)$ for the first $n$ elements in increasing order when these exist. We identify increasing lists with their underlying sets.

For an uncountable set $X\subseteq T$ say a finite set $e$ **occurs at arbitrarily high levels in $X$** if, for arbitrarily large countable ordinals $\gamma$, some $s,t\in X$ of lengths at least $\gamma$ have
```math
D(s,t)\cap\gamma=e.
```
The pairs may depend on $\gamma$. Call a positive integer $j$ **unavoidable** if in every such $X$ some fixed $j$-element set occurs at arbitrarily high levels. Let $A(T)$ be the set of these integers.

**Theorem.** Assume $`\mathsf{MA}_{\aleph_1}`$. For each $n\ge 1$, the following are equivalent.

1. On an uncountable $X\subseteq T$ where every two distinct nodes disagree at least $n$ times, there is a bit $`c:[\omega_1]^n\to\{0,1\}`$ for which $c(\Delta_n(s,t))$ has no uncountable homogeneous subset.
2. There are $a,b\in A(T)$ with $1\le a\lt b\lt n$ and $b-a\notin A(T)$.

Every graph in item 1 has both factors uncountably chromatic and countably chromatic categorical product with its complement. In fact the product bound holds for **every** bit on the first $n$ positions.

Moreover $A(T)$ is closed under addition. Thus **some** finite number of positions works precisely if $A(T)$ is nonempty and is not the positive multiples of one integer. Indeed a nonempty set of positive integers closed under addition and positive differences consists of all positive multiples of its least element. For $n\le3$ the only possible test would be $a=1,b=2$, whose difference is already present. For $n=4$ the only possible failure of closure is $a=2,b=3$ with $1$ absent, since $1$ would generate all positive integers.

## Separating short disagreements

For any fixed positive integer $n$, there is a countable coloring $q_n$ of $T$ such that distinct nodes with the same color disagree at least $n$ times. We prove this from the axiom.

First consider an uncountable family of disjoint tuples of nodes, of a fixed positive finite length $r$. Their heights can be taken in successive blocks, since every countable initial part of the tree is countable. For any finite $m$ we can find $m$ tuples with corresponding entries in distinct tuples disagreeing at least $2n$ times, simultaneously in every position.

Indeed take a uniform ultrafilter on the index set of size $\aleph_1$ extending the cocountable filter. In each position $i$ form the pointwise ultrafilter limit $b_i$ of length $\omega_1$. Every given coordinate is available on a cocountable set. On an ultrafilter-large set of indices, the entry in position $i$ differs from $b_i$ at least $2n$ times on its domain. Otherwise arbitrarily long nodes differ from $b_i$ fewer than $2n$ times, so every countable restriction of $b_i$ belongs to $T$ by closure under finite changes. This gives a forbidden branch. Choose tuples one by one from the intersection of these finitely many large sets. For each earlier choice record $2n$ disagreements per position with the corresponding $b_i$, and require every later choice to agree there with $b_i$. These are only finitely many extra ultrafilter-large requirements at any step.

Now force with finite partial colorings by natural numbers satisfying the desired separation, ordered by extension. If there were an uncountable antichain, take a delta system of domains, agree on the root, and use the disjoint petals as $r$-tuples, $r>0$. Choose $r^2+1$ tuples as above, then a further tuple above them in height. For each ordered pair of positions $i,j$, its $j$-th node differs fewer than $n$ times from the $i$-th node of at most one chosen tuple. Otherwise the two earlier nodes would differ fewer than $2n$ times on their common domain. Thus some chosen tuple has no such conflict anywhere with the later one. Their colorings agree on the root and have a valid union. This proves the countable chain condition. Adding a specified node is dense by using a fresh color, so Martin's axiom gives $q_n$.

## Coloring the product

Fix $X$ as in item 1, with the separation requirement but an arbitrary bit. A product vertex is a pair of nodes. Put the longer one first, recording whether we switched, and leave the original order in case of a tie. Write the result as $(s,t)$. Give it the countable record
```math
\left(q_n(s\restriction |t|),\
       (q_n(s\restriction\xi):\xi\in D(s,t)\ \text{in increasing order})\right)
```
together with the switch flag. Compare two equal records $(s,t)$ and $(s',t')$ with $s\ne s'$ and $t\ne t'$. The cut nodes $s\restriction|t|$ and $s'\restriction|t'|$ must differ. If they were identical the lists would identify the very same bit changes, since $q_n$ is injective along a branch, giving $t=t'$.

Consequently $s,s'$ already have $n$ differences below both cuts. Through the $n$-th difference, inclusive, a change on one side must be matched by a change at the identical position on the other. Indeed the corresponding two restrictions in the lists have equal colors and differ fewer than $n$ times on their common domain, because one stops at or before the $n$-th difference. They must be the same node. The changes therefore preserve $\Delta_n$, since both bits at a changed position are flipped together. This proves that two vertices of the same product color cannot be adjacent. Repeated corresponding coordinates cannot give an edge either.

The absence of an uncountable homogeneous set gives both uncountable chromatic numbers. If desired, equality of the product chromatic number to $\aleph_0$ follows by pairing countably infinite cliques in the factors, using the Erdős–Dushnik–Miller relation in each factor.

## Aligning tuples

We will use the following consequence of coherence. Start with uncountably many disjoint $r$-tuples $v_\alpha$ of nodes, with $r$ fixed and positive. After passing to an uncountable subfamily there are fixed finite sets $e_{ij}$, including $e_{ii}=\varnothing$, and for each two distinct tuples a common increasing $n$-list $L_{\alpha\beta}$ above all these sets, such that
```math
\Delta_n(v_\alpha(i),v_\beta(j))=
\text{the first }n\text{ terms of }e_{ij}{}^\frown L_{\alpha\beta}.
\tag{1}
```
Each $e_{ij}$ is the **entire** disagreement set of positions $i,j$ within any one tuple up to a cut depending on that tuple. These cuts are unbounded. In particular if those positions come from $X$, then $e_{ij}$ occurs at arbitrarily high levels in $X$.

To see this, take the finite union of all within-tuple disagreement sets for each tuple. Thin these unions to a delta system with root $R$ and fix the membership in each individual disagreement set of every element of $R$. The intersections with $R$ are $e_{ij}$. Keep tuples of height everywhere above the root and fix the initial segment of each position through the root, using countability of levels. Recursively choose tuples and strictly increasing cuts $\gamma_\alpha$ past the root, below or at all heights of the current tuple, and greater than all earlier heights. Require that all nonroot disagreements of the current tuple be at or above its cut. Only countably many tuples are excluded by each countable bound since the nonroot sets are disjoint.

Thin so the nodes $v_\alpha(0)\restriction\gamma_\alpha$ have one $q_n$-color. They have different heights and hence differ at least $n$ times. For $\alpha\lt\beta$, take the first $n$ such differences below $\gamma_\alpha$ as $L_{\alpha\beta}$. Below that cut, outside the root, each tuple agrees internally. Through the root the initial segments are fixed from tuple to tuple. This proves (1).

Two useful consequences are immediate.

* For any two uncountable subsets of $T$ there are uncountable subsets in bijection preserving $\Delta_n$, with all these lists defined. Apply (1) to disjoint pairs with one member in each set and compare the two diagonals. In particular if a bit of $\Delta_n$ is constant on one uncountable set, the same bit value occurs constantly on some uncountable subset of **every** uncountable set. The value is unique.
* For any $1\le j\lt n$ outside $A(T)$, every uncountable set has an uncountable subset with all lists defined and no fixed $j$-set occurring at arbitrarily high levels. Transfer from a set witnessing avoidability. On a separated set such an occurrence is equivalent to having fixed first $j$ differences with unbounded $(j+1)$-st difference. This condition is read from $\Delta_n$.

We can also see directly that $A(T)$ is closed under addition. If $a,b$ are unavoidable and $X$ is uncountable, take a fixed $a$-set $e$ occurring up to unboundedly many increasing cuts. At each cut choose a witnessing pair and restrict both nodes to the cut. Thin to agreement of all first nodes through $\max e$. Apply unavoidability of $b$ to the uncountable set of first nodes, giving a fixed $b$-set $f$ occurring at arbitrarily high levels, necessarily above $\max e$. At such a level compare the original first node from one pair with the original second node from the other. The disagreements are exactly $e\cup f$ below the level, as required.

## From a missing difference to a graph

Suppose $a,b$ satisfy item 2, and write $m=b-a$. Since $m$ is avoidable, take an uncountable set $Y$ with all $\Delta_n$ defined and no fixed $m$-set occurring up to arbitrarily high levels. There is a function $g:\omega_1\to\omega_1$ such that throughout $Y$, when $\Delta_n$ has entries $\xi_1,\ldots,\xi_n$,
```math
\xi_{m+1}\le g(\xi_m).
```
For each fixed initial $m$-list the next entry is bounded. Only countably many initial lists end at any given ordinal. By the bijection consequence of (1), this **same** bound holds on an uncountable subset of every uncountable set, with the same $g$.

Take an uncountable $X$ with at least $n$ differences on every pair, using $q_n$. Color by
```math
c(\xi_1,\ldots,\xi_n)=1
\quad\Longleftrightarrow\quad
\xi_{b+1}>g(\xi_b).
```
In any uncountable $Z\subseteq X$, unavoidability of $b$ gives a pair of bit one, by holding the first $b$ entries fixed and taking the next sufficiently large.

For bit zero take a fixed $a$-set $e$ occurring in $Z$ up to arbitrarily high cuts. Restrict witnessing pairs to increasing cuts as in the addition argument. Thin to agreement of the first nodes through $\max e$, then take an uncountable subset of these first nodes on which the bound for $m$ holds with all lists defined. Compare the original first node from one pair with the original second node from another. Up to the smaller cut the disagreements are $e$ followed by those of the two restricted first nodes. Thus entries $b,b+1$ satisfy the bound, giving bit zero. This proves item 1.

## How the color of a shorter list is determined

For the converse we will use a simple observation about any lengths for which the homogeneous-set conclusion is available. Write $R(c)$ for the unique color of an uncountable homogeneous set for the bit $c$ of the first $k$ differences, when one exists. By (1) this value can be achieved inside any uncountable subset. For a fixed list $e$ of length $j\lt k$ define a bit on $(k-j)$-lists by
```math
c_e(f)=c(e{}^\frown f)
```
when $f$ lies strictly above $e$, assigning zero elsewhere. This convention elsewhere never affects $R$, since one can first thin to a common initial segment through $e$.

Suppose $j\in A(T)$ and that $R(c)$, all $R(c_e)$ for $|e|=j$, and $R(u)$ for the bit $u(e)=R(c_e)$ exist. Then
```math
R(c)=R(u).
\tag{2}
```
Indeed take an uncountable set simultaneously homogeneous for $c$ and $u$, and choose a fixed $j$-set $e$ occurring at arbitrarily high levels in it. Thus $u(e)=R(u)$. Again restrict the witnessing pairs to increasing cuts and fix the first nodes through $\max e$. Find an uncountable subset of those first nodes homogeneous for $c_e$ with the required lists defined. Comparing an original first node with the other pair's original second node computes $c$ as $R(c_e)=u(e)$, giving (2).

## The converse by induction

Assume item 2 fails. We prove by induction on $n$ that every bit $c$ of the first $n$ differences has $R(c)$ defined. The hypothesis persists for all shorter lengths. Put
```math
J=A(T)\cap\{1,\ldots,n-1\}.
```
For each $j\in J$, the induction hypothesis gives both the bit $u_j(e)=R(c_e)$ for $|e|=j$ and its value $R(u_j)$.

These values coincide. In fact take $i\lt j$ in $J$. Then $j-i\in A(T)$ by failure of item 2. For each $i$-list $e$, apply (2) to $c_e$ with split length $j-i$. The resulting bit on $(j-i)$-lists agrees with $(u_j)_e$ on lists above $e$. Hence
```math
u_i(e)=R((u_j)_e).
```
Applying (2) to $u_j$ with split length $i$ now gives $R(u_j)=R(u_i)$. Every use of (2) here is at a length strictly below $n$.

Let $r$ be this common color, or zero if $J$ is empty. Suppose $c$ has no uncountable homogeneous set of either color. Choose an uncountable $X$ with all lists defined. Thin finitely often so that

* for $j\in J$, every pair has $u_j(\Delta_j)=r$,
* for $1\le j\lt n$ outside $J$, no fixed $j$-set occurs at arbitrarily high levels.

This uses the two consequences of (1). If $n=1$ both requirements are empty.

Consider the poset of finite subsets of $X$ homogeneous for $c$ of color $r$, including all singletons, ordered by reverse inclusion. Suppose there is an uncountable antichain. Discard a common delta-system root and work with disjoint petals of one fixed size. Two petals still cannot have homogeneous union since all incidences with the root were already correct. Apply (1) to the petals. For mixed pairs between two petals, consider the corresponding fixed list $e_{ij}$.

* If $|e_{ij}|\ge n$, the first $n$ positions are already those of a within-petal pair, so the mixed color is $r$.
* If $0\lt |e_{ij}|=j'\lt n$, occurrence at arbitrarily high levels in $X$ implies $j'\in J$. The within-petal restriction gives $R(c_{e_{ij}})=u_{j'}(e_{ij})=r$. Thin the family so that the zeroth positions of the petals are homogeneous of this color for $c_{e_{ij}}$. This can be done for each of the finitely many such lists in turn. By (1), the first $n-j'$ entries of $L_{\alpha\beta}$ then give $r$ for the continuation after $e_{ij}$.
* If $e_{ij}$ is empty, the mixed color equals the color of the zeroth-position diagonal. Among the remaining petals two have this diagonal of color $r$, since otherwise their zeroth positions give an uncountable homogeneous set of the other color.

These two petals are compatible, a contradiction. Thus the poset has the countable chain condition. As in the [finite-clique argument](https://github.com/1337isnot1337/solved-conjectures/blob/930eaf9e943a77571a09a7365bee179ed5d97105/work/1067-hedetniemi-uncountable-complementary-graphs/COINCIDENCES.md#using-martins-axiom), there is a condition below which every condition has unbounded union of extensions. Otherwise a countable maximal antichain of conditions with countable such unions would cover all singletons by compatibility. Here unboundedness refers to heights. Apply Martin's axiom in this cone, requiring nodes above every countable height. The union of the filter is uncountable and homogeneous, the last contradiction. This completes the induction.

## Limits

This characterization concerns one tree and a fixed finite list of disagreement **positions**. It leaves the possible sets $A(T)$ to be determined. Even a proof that all these sets are closed under positive differences would rule out only this particular family of graphs under the stated axiom. The general ZFC question is open here.
