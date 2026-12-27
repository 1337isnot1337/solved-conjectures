# Computing the polynomial removal threshold by finite graphs

OpenAI Codex and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3649)

Research draft. This gives a formula for the threshold and a finite approximation procedure. The comparison with the homomorphism threshold in Section 6 of Gishboliner, Jin and Sudakov remains open here.

## 1. The formula

Graphs are finite, simple and undirected. Write $H\to G$ for the existence of a graph homomorphism. Fix a graph $H$ with $h$ vertices, at least one edge and no isolated vertices. We deal with isolated vertices at the end. A copy is an injective homomorphism. Write $\delta_{\rm poly}(H)$ for the infimum of the numbers $\gamma\in[0,1]$ for which there are constants $c,C>0$ with the following property. If $0<\varepsilon\le 1$ and an $n$-vertex graph $G$ of minimum degree at least $\gamma n$ contains at least $\varepsilon n^2$ edge-disjoint copies of $H$, then it contains at least $c\varepsilon^C n^h$ copies. Changing to one constant $\mu$ with $c=\mu$ and $C=1/\mu$ gives the same infimum, by decreasing $\mu$.

Take a graph $B$ on $b\ge 1$ vertices and subsets $S_i\subseteq V(B)$ indexed by $i\in V(H)$. Put

$$
 d(B,S)=\frac1b\min\left(\delta(B),\min_{i\in V(H)} |S_i|\right).
$$

For any graph $F$ equipped with a homomorphism $\ell:F\to H$, write $T(F)$ for the graph on disjoint copies of $B$ and $F$ that joins each $u\in F$ to all of $S_{\ell(u)}$ and to no other vertices of $B$. The graph $F$ may be empty.

Call $(B,S)$ an obstruction if

$$
 H\not\to T(F)\qquad\text{for every forest } F \text{ equipped with } \ell:F\to H .
$$

One need only test forests on at most $h$ vertices. Indeed, any homomorphism uses at most that many vertices of $F$. Distinct vertices of the forest may have the same label. The graph $T(H)$ with the identity labelling always contains $H$.

**Theorem.** For every nonbipartite $H$ as above,

$$
 \delta_{\rm poly}(H)=D(H):=\sup\{d(B,S):(B,S)\text{ is an obstruction}\}.
$$

The supremum can be approximated from both sides to any prescribed positive error by a finite computation. The same formula holds for bipartite $H$ if an empty supremum is assigned the value zero.

The forest test has two uses. A forest can be embedded greedily after discarding a small fraction of the given edge-disjoint copies. Conversely, if the test fails to produce a homomorphism, we can arrange that every copy contains a cycle through distinct prescribed vertex classes. The distinctness is important. A cycle whose image folds onto a path would give no useful estimate in the construction below.

## 2. Sampling

Fix $0<\eta<1$ and choose an integer $b\ge 2/\eta$ large enough that

$$
 (b+h)\exp(-\eta^2 b/2)<1/4 .
$$

In a graph of minimum degree at least $\gamma n$, sample $b$ vertices independently and uniformly with replacement. Form the graph on the $b$ indices by pulling back adjacency. With probability at least $3/4$ this graph has minimum degree at least $(\gamma-\eta)b$ and each of any $h$ specified vertices of the original graph has at least $(\gamma-\eta)b$ neighbours among the samples, counted with multiplicity.

Indeed, conditional on a given sample, its degree among the other $b-1$ indices has a binomial distribution with mean at least $(b-1)\gamma$. The distance to the lower cutoff is at least $\eta b-1\ge\eta b/2$. For each specified vertex there are $b$ trials. The assertion follows from the binomial lower tail bound and a union bound. The same proof works for membership in $h$ fixed sets of size at least $\gamma n$.

Apply the latter observation to an obstruction, pulling back the $S_i$ along with the edges. The sampled pair is still an obstruction, since projection on $B$ and the identity on $F$ give a homomorphism into the old $T(F)$. Thus if $D_b$ is the largest density of an obstruction of order $b$ (or zero if there is none), then

$$
 D_b\le D(H)\le D_b+\eta.
$$

All graphs and sets needed to find $D_b$ can be enumerated. For nonbipartite $H$, edgeless $B$ with empty sets is an obstruction. For bipartite $H$ there are no obstructions, since $H$ maps to an edge of a labelled forest.

## 3. The upper bound

Suppose $\gamma>D(H)$. Take $0<\eta<\gamma-D(H)$ and fix $b$ as above. Let $\mathcal A$ be a family of at least $\varepsilon n^2$ edge-disjoint copies of $H$ in $G$ as in Section 1.

For an ordered sample of $b$ vertices of $G$, call a member of $\mathcal A$ good if both degree requirements of Section 2 hold, using its $h$ vertices as the specified ones. The expected proportion of good members is at least $3/4$. At least half the $n^b$ samples therefore have at least half the family good. For each such sample, partition its good members by the exact sets $S_i$ of indices adjacent to the images of $i$. Keep a largest class. It has size at least $a\varepsilon n^2$ where $a=2^{-bh-1}$. The sampled graph $B$ and these sets have $d(B,S)\ge\gamma-\eta>D(H)$.

For each $i$ consider the possible images of $i$ in the retained copies as a separate list. Repeatedly discard all copies containing an entry of any list that occurs in fewer than $m_0=a\varepsilon n/(2h)$ remaining copies, deleting that entry. This discards at most $hnm_0$ copies. In particular a nonempty family remains. Each surviving entry of the list for $i$ has at least $m_0$ different neighbours in the list for $j$ whenever $ij$ is an edge of $H$. Indeed, the edges used at that entry by distinct copies are different. Every list has size at least $m_0$, since $H$ has no isolated vertices. All entries still have the required adjacencies to the sampled indices.

For each retained sample there is a forest $F$ and a map $\psi:H\to T(F)$. Discard the unused vertices of $F$. Number the vertices of $F$ from $1$ to $p\le h$. By pigeonholing over the finitely many possibilities we can fix the same $B,S,F,\ell,\psi$ for at least $\kappa n^b$ samples, where $\kappa>0$ depends only on $b,h$. Let $r$ be the number of sample indices in the image of $\psi$. Let $Q$ be the subgraph of $T(F)$ induced by $F$ and these $r$ indices. Thus $H\to Q$ by a vertex-surjective map.

Each of these samples yields at least $m_0^p$ homomorphisms $Q\to G$, counting repetitions of maps across samples. Use the prescribed sampled vertices for the indices. Root each tree of $F$ and choose the image of each forest vertex from the list of its label, in parent-first order. There are at least $m_0$ choices at every step, including at isolated roots. The list property supplies all required edges to the indices. A given map on $Q$ fixes the $r$ used sample positions, so is counted at most $n^{b-r}$ times. Writing $t(J,G)$ for the number of homomorphisms divided by $n^{|V(J)|}$ gives

$$
 t(Q,G)\ge \kappa (a\varepsilon/(2h))^p.
$$


Duplicating a vertex into two independent twins at least squares the homomorphism density. To see this, expose the independent uniform images of all the other vertices. Multiply the indicator that their edges are respected by the proportion of allowed choices for the last vertex. For twins the integrand is its square, so the assertion follows from the second moment inequality. After $h-p-r$ duplications according to the fibres of $\psi$, the graph contains $H$ as a spanning subgraph. Consequently $t(H,G)\ge c_0\varepsilon^{C_0}$ for some fixed $0<c_0\le1$ and $C_0>0$ independent of $G,\varepsilon$.

At most $\binom h2 n^{h-1}$ maps have a collision. If $n\ge 2\binom h2/(c_0\varepsilon^{C_0})$ this leaves at least half the lower bound for injective maps. Otherwise the one copy guaranteed by the hypothesis already gives density at least $(c_0\varepsilon^{C_0}/(2\binom h2))^h$. This proves the upper bound, including the bipartite case.

## 4. A cycle through distinct classes

Fix an obstruction $(B,S)$. We call graphs with a specified homomorphism into $H$ labelled graphs. A label-preserving map is a graph homomorphism that commutes with the labellings. For each $\phi:H\to T(H)$ let $U_\phi$ be the set of vertices sent to the $H$ side. Equip $R_\phi=H[U_\phi]$ with the labelling $\phi|_{U_\phi}$. There is at least one such graph, from the identity on $H$.

Order the finitely many $R_\phi$ by existence of a label-preserving map, identifying mutually mappable graphs for this ordering. Choose a minimal one $R=R_\phi$. Thus whenever $R_{\phi'}$ maps to $R$ preserving labels, $R$ also maps to $R_{\phi'}$ preserving labels. Set $U=U_\phi$. The graph $T(R)$ admits a homomorphism from $H$ that keeps the vertices of $U$ distinct, using vertex $v$ of $R$ for $v\in U$ and $\phi(v)\in B$ for $v\notin U$.

Take an induced subgraph $C$ of $R$ of minimum order admitting a label-preserving map $R\to C$. Every label-preserving endomorphism of $C$ is injective, since otherwise composition gives a smaller choice. The map $R\to C$ extends by the identity on $B$ to $T(R)\to T(C)$. Hence $C$ contains a cycle, since a forest would contradict the obstruction property.

**Claim.** Every homomorphism $f:H\to T(R)$ sends a simple cycle of $H$ injectively to a simple cycle of $R$.

Project $T(R)\to T(H)$ by the labelling and the identity on $B$, and compose with $f$ to get $\phi'$. By definition, $f$ induces a label-preserving map $R_{\phi'}\to R$. Minimality gives a map in the opposite direction. The composition

$$
 C\ \hookrightarrow\ R\ \longrightarrow\ R_{\phi'}\
 \xrightarrow{\,f\,} R\ \longrightarrow\ C
$$

preserves labels and so is injective. In particular a cycle in $C$ maps to a simple cycle in $R_{\phi'}\subseteq H$ whose image under $f$ is simple. This proves the claim.

## 5. The lower bound

Take $0\le\gamma<d(B,S)$ for the obstruction fixed in Section 4. Choose an integer $L\ge h$ so large that

$$
 \frac{Lb}{Lb+|U|}d(B,S)>\gamma.
$$

Let $\mathcal Z$ consist of all simple cycles in $R$ up to starting point and direction. Put $k=|\mathcal Z|\ge1$. Fix for each $Z$ an ordering $z_1,\dots,z_s$ along the cycle and a bijection $\lambda_Z:V(H)\to\{1,\dots,h\}$ increasing along this ordering. This uses $R=H[U]$.

We use a version of the Behrend construction. For all sufficiently large $m$ there is $X\subseteq\{1,\dots,m\}$ of size at least $m\exp(-O_h(\sqrt{\log m}))$ such that if $x_1,\dots,x_j,y\in X$ and $d_i$ are positive integers with $\sum d_i\le h$, then

$$
 \sum d_i x_i=\left(\sum d_i\right)y
 \quad\Longrightarrow\quad x_1=\cdots=x_j=y.
$$

Indeed set $q=\lfloor\sqrt{\log m}\rfloor$ and $w=\lfloor m^{1/q}\rfloor$. Take one plus every integer with $q$ base-$w$ digits each smaller than $w/h$. Restrict to a most frequent value of the sum of squares of the digits. This leaves at least $(w/h)^q/(qw^2+1)$ choices, giving the stated size since $w^q\ge m2^{-q}$. Subtract the added ones in a relation. There are no carries, so the digit vector of $y$ is a weighted mean of vectors on the same sphere. Equality of norms forces equality of all the vectors.

Write $M=(h+1)m$ and $[M]=\{1,\dots,M\}$. Replace each vertex of $R$ by one class $[M]^k$ and each vertex of $B$ by a class consisting of $L$ disjoint copies of $[M]^k$. Keep all edges allowed by $T(R)$ with at least one endpoint in a class of $B$. There will be no edges inside any class. Whatever the edges between classes of $R$, every vertex has at least $d(B,S)bLM^k>\gamma n$ neighbours on the $B$ side, where $n=(Lb+|U|)M^k$.

For $v\in U$ use the class of $v$ as its block. For each $v\notin U$ reserve a separate block $[M]^k$ in the class of $\phi(v)$, possible since $L\ge h$. For each $a\in[m]^k$ and $x\in X^k$, plant the copy of $H$ with $v$ represented in its block by

$$
 y_v=\big(a_Z+\lambda_Z(v)x_Z\big)_{Z\in\mathcal Z}.
$$

Between classes of $R$ keep only the edges used by these copies. All required edges touching the $B$ side are present by the map $H\to T(R)$ of Section 4. The blocks are disjoint, so every planted edge specifies its two vertices of $H$. Subtracting the corresponding coordinates recovers $x$, and then $a$. Thus the $(m|X|)^k$ copies are edge-disjoint.

Every copy in the resulting graph projects to a homomorphism $H\to T(R)$. By the claim it uses edges around some $Z$ through the classes of $z_1,\dots,z_s$ in that order. Write $u_i$ for the $Z$ coordinate of the vertex in the class of $z_i$ and $d_i=\lambda_Z(z_{i+1})-\lambda_Z(z_i)>0$ for $1\le i<s$. Each edge comes from a planted copy. Thus

$$
 u_{i+1}-u_i=d_i x_i\quad(1\le i<s),\qquad
 u_s-u_1=\left(\sum_{i<s} d_i\right)x_s
$$

for some $x_1,\dots,x_s\in X$. The sum of coefficients is at most $h-1$. The property of $X$ makes the $x_i$ equal, leaving at most $M^2$ possibilities for all $s$ coordinates together. The other coordinates contribute at most $M^{(k-1)s}$ possibilities. Since $s\ge3$, there are at most $M^{ks-1}$ choices on the cycle. Summing over the bounded number of cycles and their placements in $H$, and allowing arbitrary images of the other vertices, gives at most $O_H(n^h/M)$ copies.

Here $\varepsilon=(m|X|)^k/n^2\ge c_1\exp(-c_2\sqrt{\log m})$ for constants independent of $m$. For every fixed exponent $A>0$ we have $1/M=o(\varepsilon^A)$. Thus polynomial removal fails at $\gamma$. Taking the supremum over obstructions proves the theorem.

## 6. Isolated vertices

If $H$ has at least one edge and $s$ isolated vertices, remove those vertices to get $H_0$. Restricting edge-disjoint copies preserves their number. Conversely, for $n\ge h$ every edge-disjoint family for $H_0$ extends to one for $H$. For $n\ge 2h$ each copy of $H_0$ has between $(n/2)^s$ and $n^s$ extensions. Smaller orders do not affect the threshold, since the presence of a single copy gives a positive lower bound on the density for bounded $n$. Hence $\delta_{\rm poly}(H)=\delta_{\rm poly}(H_0)$.

## Sources and scope

Jacob Fox and Yuval Wigderson introduced these thresholds in [Minimum degree and the graph removal lemma](https://arxiv.org/abs/2105.09194). We follow Lior Gishboliner, Zhihan Jin and Benny Sudakov, [The minimum degree removal lemma thresholds](https://arxiv.org/abs/2301.13789), Definition 1.1 and Section 6. The construction in Section 5 uses the cycle coordinates of [the paper on density of polynomial removal thresholds for 3-chromatic graphs](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md), Section 3. The additional step here is to force such a cycle from a failed forest test with no circular colouring assumption.

If you use this argument, please cite the version you used.
