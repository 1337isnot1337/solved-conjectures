# Tree-type colourings for Erdős #1218

This note reduces the natural class of stepping-up colourings to a colouring of comparable pairs of nodes. It then shows exactly which configurations such a colouring must defeat, and proves that one family of natural repairs is impossible. It does not solve the problem.

Throughout assume GCH. Let $`\kappa`$ be singular and put $`\mu=\mathrm{cf}\,\kappa`$, so that $`\kappa`$ is a strong limit. For #1218, $`\kappa=\aleph_{\omega_{\omega+1}}`$ and $`\mu=\aleph_{\omega+1}`$. Write $`T={}^{<\kappa}2`$ and $`B={}^{\kappa}2`$. Then $`\lvert T\rvert=\kappa`$ and $`\lvert B\rvert=2^\kappa=\kappa^+`$.

## 1. Meet trees

For distinct $`x,y\in B`$ let $`x\wedge y=x\restriction\delta(x,y)`$, where $`\delta(x,y)`$ is the first coordinate at which they differ. For $`X\subseteq B`$ with $`\lvert X\rvert\ge2`$, the *meet tree* $`M(X)`$ is the set of nodes $`x\wedge y`$ with $`x\ne y`$ in $`X`$. Every node $`s\in M(X)`$ has two *sides*: the points of $`X`$ through $`s^\frown0`$ and those through $`s^\frown1`$.

Three points have exactly two meet nodes $`s\subsetneq t`$. Here $`s`$ is the meet of all three, and $`t`$ is the meet of the two points on the same side of $`s`$. The *side bit* of the triple is $`t(\mathrm{ht}\,s)`$. Four points have exactly three meet nodes. These form either a chain $`s\subsetneq t\subsetneq u`$ or a *fork*: a node $`s`$ with one meet node on each side.

Fix a function $`G`$ defined on pairs $`s\subsetneq t`$ of nodes of $`T`$, with values in $`\omega`$. It induces a colouring $`c_G`$ of $`[B]^3`$:

```math
c_G(\{x,y,z\})=\begin{cases}0 & \text{if } G(s,t)=0,\\ 2G(s,t)+t(\mathrm{ht}\,s)-1 & \text{otherwise,}\end{cases}
```

where $`s\subsetneq t`$ are the two meet nodes of the triple. So every non-zero value of $`G`$ is split into two colours by the side bit. We call colourings of this form *tree-type*. The classical stepping-up colourings, with $`G(s,t)=g(\mathrm{ht}\,s,\mathrm{ht}\,t)`$, are of this kind. So is any colouring that depends only on the two meet nodes and the side bit.

**Lemma 1 (4-sets).** Suppose that for every chain $`s\subsetneq t\subsetneq u`$ in $`T`$ and every $`n\ge1`$ it is not the case that $`G(s,t)=G(s,u)=G(t,u)=n`$. Then no colour $`m\ge1`$ of $`c_G`$ has a homogeneous set of size 4.

*Proof.* Let $`Q`$ be a 4-set.

If its meet nodes form a chain $`s\subsetneq t\subsetneq u`$, then one point leaves at $`s`$, one at $`t`$, and two split at $`u`$. The four triples have meet pairs $`(s,t),(s,t),(s,u),(t,u)`$. A homogeneous colour $`m\ge1`$ would force $`G(s,t)=G(s,u)=G(t,u)\ge1`$, which the hypothesis forbids.

If the meet nodes form a fork, with $`t`$ above $`s^\frown0`$ and $`t'`$ above $`s^\frown1`$, then the triple made of the pair below $`t`$ and one point above $`t'`$ has meet pair $`(s,t)`$ and side bit 0. The triple made of one point above $`t`$ and the pair below $`t'`$ has meet pair $`(s,t')`$ and side bit 1. These two triples are not both coloured $`m\ge1`$, because the side bits differ. ∎

**Lemma 2 (colour 0).** A set $`H\subseteq B`$ is $`c_G`$-homogeneous of colour 0 if and only if $`G(s,t)=0`$ for all comparable $`s\subsetneq t`$ in $`M(H)`$.

*Proof.* Each triple of $`H`$ has its two meet nodes in $`M(H)`$, and they are comparable. Conversely, let $`s\subsetneq t`$ be comparable nodes of $`M(H)`$. Take two points of $`H`$ splitting at $`t`$, and a point of $`H`$ on the side of $`s`$ not containing $`t`$. These three points have meet pair $`(s,t)`$. ∎

So, among tree-type colourings, #1218 asks for $`G`$ such that (i) every non-zero colour is triangle-free on every chain of $`T`$, and (ii) there is no $`H\subseteq B`$ of size $`\kappa`$ whose meet tree is $`G`$-null on comparable pairs. Call such an $`H`$ a *null tree* of size $`\kappa`$.

## 2. Every null tree of size $`\kappa`$ contains a comb

For $`s\in T`$ let $`N_H(s)`$ be the number of points of $`H`$ through $`s`$.

**Lemma 3 (counting branches).** Let $`H\subseteq B`$ and suppose every chain of $`M(H)`$ has fewer than $`\nu`$ elements. Then $`\lvert H\rvert\le2^{<\nu}`$.

*Proof.* Send $`x\in H`$ to the sequence of sides it takes at the meet nodes on its path, listed by height. Two distinct points first part at some meet node, and their sequences differ at the position of that node. So the map is injective, and its values are 0-1 sequences of length less than $`\nu`$. ∎

**Lemma 4 (combs).** Let $`H\subseteq B`$ with $`\lvert H\rvert=\kappa`$. Assume every chain of $`M(H)`$ has fewer than $`\kappa`$ elements. Define the *spine* of $`H`$ by recursion. Let $`s_0`$ be the meet of $`H`$. Let $`s_{\zeta+1}`$ be the meet of the points of $`H`$ through $`s_\zeta{}^\frown\epsilon_\zeta`$, where $`\epsilon_\zeta`$ is the side of $`s_\zeta`$ carrying more points of $`H`$ (side 1 on ties). At a limit stage $`\zeta`$, let $`s_\zeta`$ be the meet of the points of $`H`$ through every earlier $`s_\eta{}^\frown\epsilon_\eta`$. Stop as soon as fewer than two points remain. Let $`O_\zeta`$ be the set of points of $`H`$ on the side $`1-\epsilon_\zeta`$ of $`s_\zeta`$, and let $`\theta`$ be the length of the spine. Then:

1. $`\langle s_\zeta:\zeta<\theta\rangle`$ is a chain in $`M(H)`$, so $`\theta<\kappa`$.
2. $`H=\bigcup_{\zeta<\theta}O_\zeta\cup R`$, where $`R`$ consists of the points passing every $`s_\zeta{}^\frown\epsilon_\zeta`$. In particular $`\lvert R\rvert\le1`$.
3. $`\sup_{\zeta<\theta}\lvert O_\zeta\rvert=\kappa`$. If moreover $`\lvert O_\zeta\rvert<\kappa`$ for every $`\zeta`$, then $`\theta\ge\mu`$.

*Proof.* Each $`s_{\zeta+1}`$ extends $`s_\zeta{}^\frown\epsilon_\zeta`$, and the limit nodes extend all earlier ones. So the spine is a chain, and (1) follows from the hypothesis. A point of $`H`$ either leaves the spine on the minority side at some first $`s_\zeta`$, and then lies in $`O_\zeta`$, or passes every node on the majority side, and then lies in $`R`$. The recursion stops only when $`\lvert R\rvert\le1`$. This gives (2). For (3), we have $`\kappa=\lvert H\rvert\le\theta\cdot\sup_\zeta\lvert O_\zeta\rvert+1`$ with $`\theta<\kappa`$. Since $`\kappa`$ is a limit cardinal, $`\sup_\zeta\lvert O_\zeta\rvert=\kappa`$. If all the $`\lvert O_\zeta\rvert`$ are below $`\kappa`$, their supremum can only be $`\kappa`$ when $`\theta\ge\mathrm{cf}\,\kappa=\mu`$. ∎

So a null tree $`H`$ of size $`\kappa`$ has one of two shapes. Either one tooth $`O_\zeta`$ has size $`\kappa`$; it is then itself a null tree of size $`\kappa`$, sitting above $`s_\zeta{}^\frown(1-\epsilon_\zeta)`$. Or $`H`$ is a *null comb*: all teeth are smaller than $`\kappa`$, and the spine has length at least $`\mu`$. (We do not claim that descending through teeth of size $`\kappa`$ always ends in a comb. A colouring that kills null combs must also handle that case.)

In a null comb, the spine is a $`G`$-null chain of length at least $`\mu`$. Each tooth $`O_\zeta`$ satisfies $`G(s_\eta,t)=0`$ for every $`\eta\le\zeta`$ and every meet node $`t`$ of $`O_\zeta`$ (the pair $`(s_\eta,t)`$ is comparable). The teeth are themselves null trees, and their sizes are cofinal in $`\kappa`$. Conversely, every null comb is a null tree. This is exactly the configuration that defeats the classical stepping-up of a pair colouring $`g`$ on heights. Over a bounded set of spine heights, Erdős–Rado provides null spines of length $`\mu`$, and the teeth can sit higher up.

## 3. Bounding where colour 0 may go does not work

The natural repair is to forbid colour 0 on pairs that are "too far apart" in one direction. Then the teeth would be small, or the spine would be bounded and the comb would be small. Lemma 5 shows that every repair of this kind fails, because the colours $`n\ge1`$ would have to carry a large complete graph.

**Lemma 5.** Let $`\nu\ge(2^{\aleph_0})^+`$ be regular. Let $`h:[\nu]^2\to\omega`$ be a colouring in which every colour $`n\ge1`$ is triangle-free. Then some $`\alpha<\nu`$ has an unbounded 0-neighbourhood $`\{\zeta>\alpha:h(\alpha,\zeta)=0\}`$.

*Proof.* Suppose every 0-neighbourhood is bounded, and let $`\varphi(\alpha)<\nu`$ bound the 0-neighbourhood of $`\alpha`$. Choose $`\alpha_\xi`$ for $`\xi<(2^{\aleph_0})^+`$ with

```math
\alpha_\xi>\sup_{\eta<\xi}\varphi(\alpha_\eta).
```

This is possible because $`\nu`$ is regular and $`\nu>(2^{\aleph_0})^+`$, or $`\nu=(2^{\aleph_0})^+`$ and each supremum is taken over fewer than $`\nu`$ ordinals. Then $`h(\alpha_\eta,\alpha_\xi)\ge1`$ for all $`\eta<\xi`$. By the Erdős–Rado theorem $`(2^{\aleph_0})^+\to(\aleph_1)^2_{\aleph_0}`$, some colour $`n\ge1`$ is constant on $`[Y]^2`$ for an uncountable $`Y`$, and $`Y`$ contains a triangle of colour $`n`$. ∎

The same argument applies along any branch of $`T`$, and to the heights of $`T`$ with $`\nu=\mu`$, because $`\mu=\aleph_{\omega+1}\ge(2^{\aleph_0})^+=\aleph_2`$ under GCH. It gives the following consequences for #1218.

- No function $`\varphi`$ can confine colour 0 on one side of each node to heights below $`\varphi`$ of the lower node. Choosing one height in each block of a sufficiently spread sequence would give a complete graph on $`\aleph_2`$ heights in the non-zero colours.
- Colour 0 cannot be restricted to pairs whose upper height has a fixed parity of level, or any rule that excludes colour 0 on all pairs among some $`\aleph_2`$ heights.
- In general, for any tree-type $`G`$ and any branch $`b`$, the pairs of heights forced to have non-zero $`G`$-colour along $`b`$ contain no complete graph on $`\aleph_2`$ heights.

What remains open is whether node-dependent information can kill every null comb with $`\mu`$ teeth of unbounded size while satisfying these constraints. That information could be the actual bits of the meet nodes, colourings of $`[\mu]^2`$ applied to levels, or scales. The colouring may also use more than the meet tree, for example a well-order of $`B`$ of type $`\kappa^+`$, as the "+1" results of EHR 1965 do.

## 4. Height-type colourings: an exact criterion

Call $`G`$ *height-type* if $`G(s,t)=g(\mathrm{ht}\,s,\mathrm{ht}\,t)`$ for a colouring $`g:[\kappa]^2\to\omega`$. These are the colourings of the classical negative stepping-up lemma. Condition (i) of §1 then says exactly that every colour $`n\ge1`$ of $`g`$ is triangle-free. For $`e<\kappa`$ write $`N_0(e)=\{x\neq e:g(e,x)=0\}`$.

**Lemma 6 (successor step).** Let $`g`$ have triangle-free colours $`n\ge1`$, and let $`W\subseteq\kappa`$ with $`\lvert W\rvert=\kappa`$. Then some $`e\in W`$ has $`\lvert N_0(e)\cap W\rvert=\kappa`$. The same holds with $`W`$ replaced by $`W\setminus\gamma`$ for any $`\gamma<\kappa`$.

*Proof.* Suppose instead that $`\lvert N_0(e)\cap W\rvert<\kappa`$ for every $`e\in W`$. Choose $`y_\xi\in W`$ for $`\xi<\aleph_2`$ with $`y_\xi\notin\bigcup_{\eta<\xi}N_0(y_\eta)`$ and $`y_\xi\ne y_\eta`$. This is possible because the union has at most $`\aleph_1`$ terms, each of size less than $`\kappa`$, and $`\mathrm{cf}\,\kappa=\mu>\aleph_1`$, so the union has size less than $`\kappa`$. Then all pairs of $`\{y_\xi:\xi<\aleph_2\}`$ have colour at least 1. By GCH and the Erdős–Rado theorem $`\aleph_2\to(\aleph_1)^2_{\aleph_0}`$, some colour $`n\ge1`$ has an uncountable homogeneous set, hence a triangle. This is a contradiction. The second claim is the first applied to $`W\setminus\gamma`$, which still has size $`\kappa`$. ∎

**Proposition 7 (combs from persistent neighbourhoods).** Let $`g`$ be height-type with triangle-free colours $`n\ge1`$. Suppose there is an increasing sequence $`\langle e_\eta:\eta<\mu\rangle`$ such that for every $`\zeta<\mu`$ the set

```math
W_\zeta=\bigcap_{\eta\le\zeta}N_0(e_\eta)
```

has size $`\kappa`$, and $`e_\zeta\in\bigcap_{\eta<\zeta}N_0(e_\eta)`$ for every $`\zeta`$. Then $`c_G`$ has a homogeneous set of colour 0 and size $`\kappa`$.

*Proof.* The spine heights $`E=\{e_\eta\}`$ are pairwise $`g`$-null by the second hypothesis. Fix cardinals $`\nu_\zeta<\kappa`$ cofinal in $`\kappa`$. Since $`\lvert W_\zeta\setminus(e_\zeta+1)\rvert=\kappa`$ and $`\kappa`$ is a strong limit, Erdős–Rado gives a set $`X_\zeta\subseteq W_\zeta\setminus(e_\zeta+1)`$ of size $`\nu_\zeta`$ that is homogeneous for $`g`$. It must have colour 0, because the other colours are triangle-free.

Build $`H`$ as follows. Take the spine path that has bit 1 at every height in $`E`$ and bit 0 elsewhere, with nodes $`s_\zeta`$ of height $`e_\zeta`$. Above $`s_\zeta{}^\frown0`$, put the full binary tree that splits exactly at the heights in $`X_\zeta`$, with every other coordinate 0. Let $`H`$ be the set of its branches together with the spine path.

The meet nodes of $`H`$ are the $`s_\zeta`$ and the nodes of the teeth. Comparable pairs are of three kinds: two spine nodes; a spine node $`s_\eta`$ and a node of tooth $`\zeta\ge\eta`$; or two nodes of one tooth. Their heights lie in $`E`$, in $`\{e_\eta\}\times X_\zeta\subseteq\{e_\eta\}\times N_0(e_\eta)`$, or in $`X_\zeta`$ respectively, so all are null. By Lemma 2, $`H`$ is 0-homogeneous, and $`\lvert H\rvert\ge\sup_\zeta2^{\nu_\zeta}=\kappa`$. ∎

So a height-type solution of #1218 exists only if $`g`$ makes every such sequence collapse. By Lemma 6, an adversary can always continue at successor stages. Any collapse must therefore happen at a limit stage $`\zeta<\mu`$, where the intersection of fewer than $`\mu`$ sets of size $`\kappa`$ can drop below $`\kappa`$. This seems to be exactly the point where the EHR stepping-up argument fails for a singular entry. Lemma 5 already rules out the simplest ways to force a collapse: a bounded 0-neighbourhood for every vertex, and any rule that forbids colour 0 on all pairs among $`\aleph_2`$ heights.

**Remark (why more than heights cannot help much).** A colouring may also use the bits of the meet nodes, the free bits of the three points above them, or a well-order of $`{}^\kappa2`$. Against colour-0 sets of size $`\kappa`$ this extra freedom gives little. Every node has $`\kappa^+`$ branches through it. So an adversary can place the meet nodes at distinct heights, choose all bits off the meet heights, and realise any well-ordering pattern of length less than $`\kappa^+`$. We have not turned this into a theorem. It explains why the null comb, a purely height-level configuration, is the natural target.

## 5. Relation to the colourings of EHR 1965

[`literature.md`](literature.md) records the statements, read from the 1965 scan. Two of EHR's results come close to #1218 under GCH.

- **Theorem 14** gives $`\kappa^+\not\to(\kappa,(4)_{\aleph_\omega})^3`$. It colours a monotone triple by the *levels* of its two splitting points along a cofinal sequence of length $`\mu`$. Same-level triples get colour 0. Different-level triples get colours from a triangle-free colouring of $`[\mu]^2`$ with $`\aleph_\omega`$ colours. That colouring exists because $`2^{\aleph_\omega}=\mu`$ (first differences in $`{}^{\aleph_\omega}2`$). "Same level" is an equivalence relation, so a monotone colour-0 set has all its splitting points in one level and has size below $`\kappa`$.
- **Corollary 8** gives $`\kappa^+\not\to(\kappa,\aleph_0,(4)_{\aleph_0})^3`$. Lemma 5F applies directly and gives $`\kappa^+\not\to(\kappa,\kappa,(4)_{\aleph_0})^3`$. Its second singular colour, the decreasing-split copy, has only finite homogeneous sets.

So #1218 asks for one of two improvements. Either reduce Theorem 14's $`\aleph_\omega`$ colours to $`\aleph_0`$, or remove Corollary 8's extra colour.

The first route has to replace the level colouring by one with a 0-class, since $`\mu\to(3)^2_{\aleph_0}`$. The natural choice is EHR's Theorem 10 colouring $`h`$, which witnesses $`\mu\not\to(\mu,(3)_{\aleph_0})^2`$. Then "same level or $`h`$-null" is no longer transitive. The colour-0 sets of size $`\kappa`$ are then exactly the null combs of §2: a spine inside one level, with teeth in the levels of an unbounded $`h`$-0-neighbourhood, which Lemma 5 forces to exist.

The level-based repairs are blocked, for these reasons.

- **Bounded 0-neighbourhoods.** Lemma 5 rules them out.
- **Uniformly small zero-sets for lower heights against higher levels.** Hajnal's free-set theorem, applied inside an $`h`$-null set of levels of size $`\aleph_2`$, gives an $`\aleph_2`$-set with all pairs non-zero. This contradicts $`\aleph_2\to(\aleph_1)^2_{\aleph_0}`$.
- **Zero-sets that depend only on levels.** Pigeonholing the at most $`2^\mu=\mu^+`$ level profiles inside one large level gives $`\mu`$ heights with a common profile, and these form a spine.

What remains is the general height-type question of §4, the collapse at limit stages. This matches EHR's remark (p. 131) that "a slight refinement of the methods used in section 14" might suffice but that they could not find it.

## 6. A sufficient condition on a pair colouring of $`\kappa`$

For $`E\subseteq\kappa`$ write $`S(E)=\{x\in\kappa\setminus E:g(e,x)=0\text{ for all }e\in E\}`$ for the set of null one-point extensions of $`E`$.

**Proposition 8.** Assume GCH, let $`\kappa`$ be singular with $`\mathrm{cf}\,\kappa>2^{\aleph_0}`$, and put $`\lambda=\kappa^+`$. Suppose $`g:[\kappa]^2\to\omega`$ satisfies:

- **(a)** every colour $`n\ge1`$ of $`g`$ is triangle-free;
- **(Z)** $`\lvert S(E)\rvert<\kappa`$ for every countably infinite $`g`$-null set $`E\subseteq\kappa`$.

Then the height-type colouring $`c_G`$, with $`G(s,t)=g(\mathrm{ht}\,s,\mathrm{ht}\,t)`$, witnesses $`\lambda\not\to(\kappa,(4)_{\aleph_0})^3`$. In particular, for $`\kappa=\aleph_{\omega_{\omega+1}}`$ such a $`g`$ answers #1218 in the affirmative.

*Proof.* By (a) and Lemma 1, no colour $`m\ge1`$ of $`c_G`$ has a homogeneous 4-set. Suppose $`H\subseteq{}^\kappa2`$ is homogeneous of colour 0 with $`\lvert H\rvert=\kappa`$. By Lemma 2, any two comparable meet nodes of $`H`$ have $`g`$-null heights.

*Step 1: an $`\omega`$-chain that keeps $`\kappa`$ points.* Let $`T^*`$ be the set of meet nodes $`s`$ of $`H`$ with $`N_H(s)=\kappa`$, ordered by inclusion. Let $`r_0`$ be the meet of $`H`$, so $`r_0\in T^*`$. Each $`s\in T^*`$ has at most two immediate successors in $`T^*`$, one on each side: the meet of the points on that side, when that side carries $`\kappa`$ points.

Suppose every $`\omega`$-chain $`r_0\subsetneq r_1\subsetneq\cdots`$ of immediate successors in $`T^*`$ has $`N_H(\bigcup_nr_n)<\kappa`$. Split each $`x\in H`$ according to the chain of $`T^*`$-nodes on its path below its first $`\omega`$ steps.

- If the chain is finite, with last element $`c`$, then $`x`$ lies on a side of $`c`$ that carries fewer than $`\kappa`$ points. There are only countably many candidates for $`c`$.
- Otherwise $`x`$ passes the limit of an $`\omega`$-chain. There are at most $`2^{\aleph_0}`$ such chains.

So $`H`$ is a union of at most $`2^{\aleph_0}`$ sets of size less than $`\kappa`$. Since $`\mathrm{cf}\,\kappa>2^{\aleph_0}`$, this gives $`\lvert H\rvert<\kappa`$, a contradiction. Hence some $`\omega`$-chain $`r_0\subsetneq r_1\subsetneq\cdots`$ of meet nodes has $`N_H(r_\omega)=\kappa`$, where $`r_\omega=\bigcup_nr_n`$.

*Step 2: the extensions are too few.* The heights $`E=\{\mathrm{ht}\,r_n:n<\omega\}`$ form a countably infinite $`g`$-null set. Let $`H''`$ be the set of points of $`H`$ through $`r_\omega`$. Each meet node $`t`$ of $`H''`$ extends every $`r_n`$, so $`\mathrm{ht}\,t\in S(E)`$. Distinct points of $`H''`$ first differ at such a height, so $`x\mapsto x\restriction S(E)`$ is injective on $`H''`$. By (Z) and GCH,

```math
\kappa=\lvert H''\rvert\le2^{\lvert S(E)\rvert}<\kappa ,
```

a contradiction. ∎

**Equivalent form of (Z).** Assume $`\mathrm{cf}\,\kappa>2^{\aleph_0}`$ and (a). Then (Z) holds if and only if:

**(Z′)** for every countably infinite null set $`R`$, fewer than $`\kappa`$ points $`x`$ have infinitely many $`g`$-zeros on $`R`$.

Indeed, (Z′) implies (Z) because every $`x\in S(E)`$ has all of $`E`$ as zeros. Conversely, assume (Z) and let $`R`$ be countably infinite and null. The points with infinitely many zeros on $`R`$ are covered by the sets $`S(Z)`$ for the at most $`2^{\aleph_0}`$ infinite subsets $`Z\subseteq R`$. Each such $`Z`$ is null, so each $`S(Z)`$ has size less than $`\kappa`$. A union of at most $`2^{\aleph_0}<\mathrm{cf}\,\kappa`$ sets of size less than $`\kappa`$ has size less than $`\kappa`$.

**Status of (Z).** The successor step of §4 (Lemma 6) always succeeds, so (Z) says exactly that the running 0-neighbourhoods of any null $`\omega`$-sequence collapse at the first limit. We have found no obstruction to (Z), but no construction either. Two observations:

- *Pattern classes.* Under (Z′), a pigeonhole argument over the at most $`2^{\aleph_0}`$ colour patterns on $`R`$ gives a pattern class $`C`$ of size $`\kappa`$. Inside $`C`$, triangle-freeness forbids the colours in the range of the pattern. So a colouring satisfying (Z) must keep, at every finite stage of this recursion, infinitely many colours available inside some class of size $`\kappa`$. This does not contradict (Z), because the classes may shrink below $`\kappa`$ at the limit.
- *Invariant schemes fail.* Suppose $`g`$ is built by recursion on heights so that a pair $`\{p,x\}`$ with $`p<x`$ can be non-null only when some countable-valued invariant $`I`$ satisfies $`I(p)\ne I(x)`$. Examples are a reserved colour of the lower point, a hitting colour of the upper point, or both. Then each class of $`I`$ is null, and some class has size $`\kappa`$. So (Z) needs non-null pairs inside every class of every such invariant.

A natural way to try for (Z) is to imitate the set-mapping proof of EHR's Theorem 10. Enumerate the countable subsets of $`\kappa`$ in type $`\kappa`$, which is possible because $`\kappa^{\aleph_0}=\kappa`$ under GCH. At each height $`x`$, choose a column $`g(\cdot,x)`$ that is non-zero somewhere on every null set enumerated earlier, while keeping every colour class of the column independent in the corresponding colour graph. Whether such a column always exists is the remaining problem.
