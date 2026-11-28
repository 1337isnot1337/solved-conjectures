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
