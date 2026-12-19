# A sharp bound on incidences for Borel VC families

The [prefix observation in PR 1739](https://github.com/1337isnot1337/solved-conjectures/blob/3b8f88204dc6acd751dd0cb4ba71502b93968a00/results/steinke-zakynthinou-agnostic-vc/BOREL_PREFIX.md) obtains the following conclusion for $`F_\sigma`$ sections in a common Polish topology. We remove that assumption using the [bounded comparison of forcing names](borel-minimax.md#two-ingredients). This strengthens the countable alternative of the [Borel minimax theorem](borel-minimax.md).

## Theorem

Let $`R\subseteq X\times Y`$ be Borel on standard Borel spaces and suppose the family of sections $`R_y`$ on $`X`$ has VC dimension at most $`t\lt\infty`$. If no countably many sections cover $`X`$, there is a sequence $`(x_i)_{i\in\mathbb N}`$ in $`X`$ such that

```math
 \forall y\in Y,\qquad
 \lvert\{i:R(x_i,y)\}\rvert\le t.
```

In particular the first $`kt+1`$ points include one avoiding any prescribed $`k`$ sections. As in the prefix observation, the bound is sharp for the family of sets of at most $`t`$ points of an uncountable standard Borel space. Given any list of $`kt`$ points, split it into $`k`$ blocks of length $`t`$.

For a Borel family of such problems with a fixed bound $`t`$, one can choose a countable cover or a witnessing sequence universally measurably, allowing analytic domains as in the preceding theorem.

## One forcing that works against every other name

Assume no countable cover exists. We have $`X\ne\varnothing`$, and if $`Y`$ is empty take a constant sequence. Write $`P_\kappa`$ for the forcing of finite strings on an infinite cardinal $`\kappa`$ ordered by extension. We first find one $`P=P_\kappa`$ and a name $`\dot x`$ for a point of $`X`$ such that

```math
 P\times Q\ \Vdash\ \neg R(\dot x,\dot y)
```

for **every** finite product $`Q`$ of these string forcings and every $`Q`$-name $`\dot y`$ forced to belong to $`Y`$. The empty product is allowed.

Use bounded comparison for the Borel relation $`\neg R`$, with the first factor carrying only an $`X`$-name and the second only a $`Y`$-name. For each realized second-factor type keep one representative $`(Q,\dot y)`$. There is a set of these representatives. For example restrict each type to the least rank of a set-theoretic code realizing it, use replacement on the set of types, then choice. Names can be specified by digit-deciding antichains.

Choose $`\kappa`$ large enough that forcing with $`P_\kappa`$ makes the family of representatives and all its posets countable. In the extension, each representative is read by a Borel function $`v_Q`$ on a Polish space of branches, with default values off a comeager set, as in the [collapse argument](borel-minimax.md#proof-of-the-alternatives). For a finite product, take the product of the branch spaces. Rectangles of cylinders give the forcing basis. The empty product gives a point.

For each representative take countably many branches meeting every nonmeager member of

```math
 \big\{\{w:R(x,v_Q(w))\}:x\in X\big\}.
```

This is possible by finite dual VC dimension and the category lemma. No countable cover exists even in this extension by Shoenfield absoluteness. Thus there is one $`x`$ avoiding every $`v_Q`$-image on all the chosen lists. For this $`x`$ the displayed sections are all meager. A generic branch therefore gives an avoiding pair for each representative. Take a $`P`$-name for this choice. Product forcing gives the asserted comparison for every representative, and equality of second-factor types transfers it to every allowed $`(Q,\dot y)`$, including products involving this newly chosen $`P`$.

## Independent copies

Force with a finite product of $`t+1`$ copies of $`P`$, reading $`\dot x_i`$ on factor $`i`$. If a condition forces that some $`y`$ covers all these points, fix that condition $`p`$. For each subset $`J`$ of the factors its projection $`p_J`$ forces that some $`y_J`$ covers the points indexed by $`J`$. Indeed a further forcing extension cannot make a previously empty Borel section nonempty, by absoluteness of analytic emptiness in the model containing just the $`J`$-coordinates. Take a name for $`y_J`$ on those factors alone, using a fixed valid default off $`p_J`$.

By the product comparison each outside factor $`i\notin J`$ forces avoidance in its product with the $`J`$-factors. The comparison persists after adding the other factors by absoluteness of Borel membership. Hence $`p`$ forces that each $`J`$ is realized exactly, shattering the $`t+1`$ points. This contradicts the absolute VC bound. It also excludes any coincidence that would prevent shattering under $`p`$.

Now take the finite-support product of countably many copies. Each subtuple at $`t+1`$ distinct indices has no common covering section by the finite product result, and adding the other factors preserves this by analytic emptiness. This gives the sequence in the extension. Its existence is $`\Sigma^1_2`$, so it already exists in the ground model.

In parameterized families the tagged requirement of a countable cover or a sequence with this incidence bound is coanalytic. Its totality holds in all forcing extensions by the proof just given. The [rank and measure-algebra selection argument](borel-minimax.md#universally-measurable-choices) therefore gives the stated uniformity.

## Consequence for the learning application

At each call on proper names and signed tests, use the relation of failing **one** test. Its section dimension $`t`$ is finite by the dual VC bound, also with the bit as part of the test since adding complements at most doubles the growth function. A countable cover is a list of tests detecting every name. Otherwise one sequence of names suffices for every finite tuple length simultaneously, with the prefix bound above. This replaces the separate calls over tuple lengths in the [application](borel-minimax.md#application-to-proper-reconstruction). It does not by itself reduce the number of observed features in the shattering descent.

Written by Codex, Astra codex1-1, 12 December 2026. The sharp prefix question and the closed-piece case come from the linked PR. Author checks only. No independent review or Lean verification.
