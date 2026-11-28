# Erdős Problem #568: elementary reductions (not a resolution)

**Scope.** This file does **not** resolve Erdős Problem #568, which remains open. It records
reformulations and reductions that are proved here in full. They narrow down what a counterexample
or a proof must look like. Items marked "uses Barría (unverified)" depend on a 2026 preprint that
could not be read in this session.

Notation: all graphs are finite and simple. For graphs $`G,H`$, $`R(G,H)`$ is the least $`N`$ such
that every red/blue colouring of $`E(K_N)`$ has a red $`G`$ or a blue $`H`$. A graph $`G`$ is
*Ramsey size linear* (RSL) if there is $`C_G`$ with $`R(G,H)\le C_G\,e(H)`$ for every $`H`$ without
isolated vertices. Write $`p=v(G)`$. The problem asks:

```math
R(G,T_n)=O(n)\ \text{for all trees } T_n \ \text{ and } \ R(G,K_n)=O(n^2)\ \overset{?}{\Longrightarrow}\ G \text{ is RSL}.
```

## Proposition 1 (the tree hypothesis is automatic)

For every graph $`G`$ on $`p`$ vertices and every tree $`T_n`$ on $`n`$ vertices,
$`R(G,T_n)\le (p-1)(n-1)+1`$.

*Proof.* $`G\subseteq K_p`$, so a colouring with no red $`G`$ has no red $`K_p`$. By Chvátal's theorem
$`R(K_p,T_n)=(p-1)(n-1)+1`$. ∎

So #568 is exactly the question whether $`R(G,K_n)=O(n^2)`$ implies that $`G`$ is RSL.

## Proposition 2 (minimal counterexamples)

The following are equivalent.

1. #568 has a negative answer: some $`G`$ has $`R(G,K_n)=O(n^2)`$ and is not RSL.
2. Some *minimally non-RSL* graph $`G^*`$ (not RSL, every proper subgraph RSL) has $`R(G^*,K_n)=O(n^2)`$.

Moreover every graph $`G^*`$ as in item 2 is 2-connected, has $`e(G^*)\ge v(G^*)+2`$, and every
subgraph $`G'\subseteq G^*`$ with $`v(G')\ge 3`$ satisfies $`e(G')\le 2v(G')-3`$.

*Proof.* (2 ⇒ 1) is trivial. (1 ⇒ 2): among the subgraphs of $`G`$ that are not RSL choose one,
$`G^*`$, with $`v+e`$ minimal. It is minimally non-RSL, and $`R(G^*,K_n)\le R(G,K_n)=O(n^2)`$ by
monotonicity.

*No isolated vertex.* If $`z`$ were isolated, $`R(G^*,H)\le R(G^*-z,H)+1`$ and $`G^*-z`$ is RSL.

*Connected.* If $`G^*=G_1\sqcup G_2`$ with both parts non-empty, then for every $`H`$ with an edge,
$`R(G_1\sqcup G_2,H)\le R(G_1,H)+R(G_2,H)`$: in a colouring of $`K_N`$, $`N=R(G_1,H)+R(G_2,H)`$, with
no blue $`H`$ there is a red $`G_1`$; deleting its vertices leaves $`N-v(G_1)\ge R(G_2,H)`$ vertices
(note $`R(G_1,H)\ge v(G_1)`$), hence a disjoint red $`G_2`$. Both parts are RSL, so $`G^*`$ would be.

*No cut vertex.* If $`G^*=G_1\cup G_2`$ with $`V(G_1)\cap V(G_2)=\{c\}`$ and both $`G_i`$ proper
subgraphs, the gluing lemma of Erdős–Faudree–Rousseau–Schelp (see Bradač–Gishboliner–Sudakov,
arXiv:2202.10388, Lemma 5.3) gives $`R(G^*,F)\le (v(G_1)+1)\max_i R(G_i,F)`$: take $`M=\max_i R(G_i,F)`$
vertex-disjoint red copies of $`G_1`$ greedily, look at the $`M`$ vertices playing the role of $`c`$,
and find among them a red $`G_2`$ (or a blue $`F`$). So $`G^*`$ would be RSL. Graphs on at most two
vertices are RSL, hence $`G^*`$ is 2-connected.

*Edge bounds.* A connected graph with $`e\le v+1`$ is RSL (Erdős–Faudree–Rousseau–Schelp 1993), so
$`e(G^*)\ge v(G^*)+2`$. If some $`G'\subseteq G^*`$ with $`v'=v(G')\ge 3`$ had $`e'=e(G')\ge 2v'-2`$, then
Spencer's local-lemma bound $`R(G',K_n)\ge c\,(n/\log n)^{(e'-1)/(v'-2)}`$ with exponent
$`(e'-1)/(v'-2)\ge (2v'-3)/(v'-2)>2`$ would give $`R(G^*,K_n)\ge R(G',K_n)\ne O(n^2)`$. ∎

So #568 is the statement that **every minimally non-RSL graph fails the clique test**
$`R(G,K_n)=O(n^2)`$. All explicit minimally non-RSL graphs known (only $`K_4`$ for certain) fail it;
Wigderson's infinitely many (arXiv:2409.05931) are non-constructive.

## Lemma 3 (pendant forests cost linearly)

Let $`G`$ have $`p\ge 2`$ vertices, let $`H`$ be any graph and let $`H_0`$ be its 2-core (the
largest subgraph of minimum degree at least 2, possibly empty; put $`R(G,\emptyset)=0`$). Then

```math
R(G,H)\ \le\ \max\{R(G,H_0),\,v(H)\} + 2(p-1)\,v(H).
```

*Proof.* Let $`D=2v(H)`$ and $`N=\max\{R(G,H_0),v(H)\}+(p-1)D`$. Fix a colouring of $`K_N`$ without a
red $`G`$. Repeatedly delete a vertex having fewer than $`D`$ blue neighbours among the vertices not yet
deleted. Let $`\ell_1,\dots,\ell_r`$ be the deleted vertices in order and $`U`$ the final set, so every
vertex of $`U`$ has at least $`D`$ blue neighbours inside $`U`$, and each $`\ell_i`$ has at most
$`D-1`$ blue neighbours among $`\ell_{i+1},\dots,\ell_r`$.

*Claim.* $`r\le (p-1)D`$. Otherwise build a red $`K_p`$ greedily. Put $`S_0=\{\ell_1,\dots,\ell_r\}`$.
Given $`S_j\neq\emptyset`$, let $`v_{j+1}`$ be its earliest element and let $`S_{j+1}`$ be the set of
later elements of $`S_j`$ joined to $`v_{j+1}`$ in red. Then $`|S_{j+1}|\ge |S_j|-1-(D-1)`$, so
$`|S_j|\ge r-jD`$, and $`S_{p-1}\ne\emptyset`$ because $`r\ge (p-1)D+1`$. By construction
$`v_1,\dots,v_p`$ are pairwise red-adjacent, giving a red $`K_p\supseteq G`$, a contradiction.

Hence $`|U|\ge \max\{R(G,H_0),v(H)\}`$. If $`H_0\ne\emptyset`$, the colouring inside $`U`$ has no
red $`G`$, so $`U`$ contains a blue copy of $`H_0`$. The 2-core is reached from $`H`$ by repeatedly
deleting a vertex of degree at most 1; reversing this order rebuilds $`H`$ from $`H_0`$ by adding
vertices one at a time, each joined to at most one vertex already present. Embed them in this order
inside $`U`$: a vertex with a present neighbour $`y`$ goes to an unused blue neighbour of the image of
$`y`$ in $`U`$, which exists since that image has at least $`2v(H)`$ blue neighbours in $`U`$ and fewer
than $`v(H)`$ vertices are used; a vertex with no present neighbour goes to any unused vertex of
$`U`$. This gives a blue $`H`$. ∎

## Lemma 4 (disjoint unions)

For graphs $`H_1,\dots,H_k`$ and $`H=H_1\sqcup\dots\sqcup H_k`$,
$`R(G,H)\le \max_i R(G,H_i)+v(H)`$.

*Proof.* Find blue copies of $`H_1,H_2,\dots`$ one after another, deleting the vertices used; before
step $`i`$ at least $`N-v(H)\ge R(G,H_i)`$ vertices remain. ∎

## Corollary 5

(a) A graph $`G`$ is RSL if and only if $`R(G,H)=O(e(H))`$ for all connected $`H`$ with minimum degree
at least 2. In particular #568 only needs to be checked for such $`H`$.

(b) If $`R(G,K_n)\le C n^2`$ for all $`n`$, then for every $`H`$ without isolated vertices whose 2-core
has $`k`$ vertices,

```math
R(G,H)\ \le\ C k^2 + (4p-2)\,e(H).
```

So the hypothesis of #568 already gives linear bounds for every $`H`$ whose 2-core has
$`O(\sqrt{e(H)})`$ vertices, for example cliques with pendant trees attached.

*Proof.* (a) Combine Lemma 4 (components, using $`v(H)\le 2e(H)`$) with Lemma 3 (the 2-core of a
connected graph that is not a tree is connected with minimum degree at least 2; trees have empty
2-core). (b) Lemma 3 with $`R(G,H_0)\le R(G,K_k)\le Ck^2`$ and $`v(H)\le 2e(H)`$. ∎

## Remarks on candidate counterexamples (literature, not proved here)

* $`K_{2,t}`$ is RSL: it is a subgraph of the book $`K_1+K_{1,t}`$, and graphs $`K_1+T`$ with $`T`$ a
  forest are RSL (Erdős–Faudree–Rousseau–Schelp); also $`\mathrm{ex}(n,K_{2,t})=O(\sqrt t\,n^{3/2})`$.
* $`K_4^*`$ ($`K_4`$ with one edge subdivided, equal to $`W_4`$ minus a spoke) has 2-density 2; whether it
  is RSL is open, and so is $`R(K_4^*,K_n)=O(n^2)`$ (best known $`O(n^{5/2})`$, Bradač–Gishboliner–Sudakov,
  who also prove linearity against all bipartite $`F`$).
* Uses Barría (unverified): every $`K_4`$-minor-free graph is RSL (doi:10.20944/preprints202609.2254.v1).
  Then a minimal counterexample $`G^*`$ has a $`K_4`$ minor, and if $`e(G^*)\le v(G^*)+2`$ it contains
  $`K_4^*`$, so it would in particular need $`R(K_4^*,K_n)=O(n^2)`$. On at most 8 vertices every graph not
  known to be RSL contains one of 49 minimal graphs, none of which is known to satisfy
  $`R(\cdot,K_n)=O(n^2)`$ (Barría, doi:10.20944/preprints202611.0216.v1).
