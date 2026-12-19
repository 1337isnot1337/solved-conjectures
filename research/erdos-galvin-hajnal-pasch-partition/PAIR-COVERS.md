# An obstruction from the two later points

This note continues [Problem 8/C](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=49), [#1052](https://github.com/1337isnot1337/solved-conjectures/issues/1052). It treats the first case of the [ZFC alternative](LOWER-LINKS.md#a-countable-family-of-simultaneous-restrictions). The forcing argument works for arbitrary triple systems.

Let $`X\subseteq\omega_1`$ be uncountable and $H$ a triple system on $X$. Write $`E_{xy}`$ for the third points of triples through $x,y$ and $`L_b`$ for the link at $b$, with $b$ isolated. Suppose every link has the **rectangle property**. This means any two uncountable subsets of $X$ have disjoint uncountable subsets with no link edge between them. The thinning can depend on the link. A finite union of links has the same property.

**Theorem.** Assume the proper forcing axiom. If $H$ has no uncountable independent set, there is a fixed finite $m\ge 2$ and a sequence in $X$ of the form
```math
s_\xi\lt\min F_\xi\le\max F_\xi\lt s_\zeta
\qquad(\xi\lt\zeta\lt\omega_1),\qquad |F_\xi|=m
```
such that
```math
\{s_\eta:\eta\le\xi\}
\subseteq \bigcup_{\{x,y\}\in [F_\xi]^2} E_{xy}
\qquad(\xi\lt\omega_1).
```
Every uncountable subsystem has such a sequence, with its own $m$. Thus an unbounded number of earlier points for occasional pairs would not suffice. A bounded number of pairs must repeatedly cover a whole growing initial segment of a single uncountable sequence.

In particular, if the order types of the sets $`E_{xy}\cap\min(x,y)`$ have a common countable bound on any uncountable subsystem with the link hypothesis, there is an uncountable independent set. Indeed a union of $k$ sets each of order type at most $\gamma$ embeds into the lexicographic order on $k$ copies of $\gamma+1$ in finite Cartesian product. Send a point to the list of the order types strictly below it in the $k$ sets. These entries are nondecreasing with at least one strict increase between distinct points of the union. The product is a countable well-order, whereas the order types in the left side of the display are unbounded in $`\omega_1`$. For $x\lt y$ the hypothesis concerns the neighbors below $x$ in the lower link of $y$. It does not require a bound on the neighbors between $x$ and $y$.

## Avoidance inside a countable model

Suppose there is no sequence as in the theorem. Let $M$ be a countable elementary submodel of a sufficiently large $H(\chi)$ containing $X,H$. Here $H(\chi)$ denotes the sets of hereditary cardinality below the regular cardinal $\chi$. Let $S\in M$ be an uncountable subset of $X$, let $B$ be a finite subset of $X\cap M$, and let $Z$ be a finite subset of $X\setminus M$.

There is $t\in S\cap M$ outside $B$ such that
```math
\{t,x,y\}\notin H\quad(x,y\in Z,\ x\ne y),
\qquad
\{t,b,y\}\notin H\quad(b\in B,\ y\in Z).
```

To see this, replace $S$ by $S\setminus B$ and put $`G=\bigcup_{b\in B} L_b`$. Suppose the conclusion fails. For every $`\rho\in M\cap\omega_1`$ the set $Z$ witnesses the following assertion in $H(\chi)$. There is a set $F\subseteq X$ of size $|Z|$ entirely above $\rho$ such that each point of $S\cap(\rho+1)$ is in some $`E_{xy}`$ for a pair in $F$ or has a $G$-neighbor in $F$. Here we use that $`M\cap\omega_1`$ is an initial segment. By elementarity the assertion holds in $M$ for every such $\rho$, hence in $H(\chi)$ for all $`\rho\lt\omega_1`$. Its parameters $S,G,X,H,|Z|$ belong to $M$.

Recursively choose $`t_\xi\in S`$ and such a witness $`A_\xi`$ for $`\rho=t_\xi`$, with every new point above all previous ones. The empty $Z$ case is immediate, so the blocks can be taken nonempty. Take disjoint uncountable index sets for the points and the blocks. Thin both sets successively by the rectangle property of $G$, once for each position in the increasing enumeration of the blocks. Position maps are injective across blocks. Now there are no $G$-edges between any retained points and any retained blocks. Interleave these two unbounded index sets, choosing a point and then a strictly later block at each step. Each selected block covers the point chosen at that step and all previous selected points by its pairs alone. This is impossible for blocks of size one and otherwise contradicts our hypothesis. The avoidance assertion follows.

## A proper forcing

Take a regular $\theta$ large enough to contain $H,X$ and every subset of every finite power of $X$ in $H(\theta)$. A condition consists of

- a proper partial vertex coloring into $\omega$ with finite domain in $X$, meaning it has no monochromatic triple,
- a finite membership chain of countable elementary submodels of $H(\theta)$ containing $X,H$ as elements.

For each pair of distinct domain points there must be a model in the chain containing the smaller and missing the larger. Order by extension of both parts. For every $`\rho\lt\omega_1`$ it is dense to have a domain point above $\rho$. Add a model containing the condition and $\rho$ on top and a new point of $X$ above its height, with a fresh color.

Take a countable $M\prec H(\chi)$ for a sufficiently large regular $\chi$, with all the parameters and the poset in $M$. Given a condition in $M$, add $`M_0=M\cap H(\theta)`$ on top. This is an elementary submodel of $H(\theta)$, and every member of the old chain belongs to $`M_0`$. We show that the resulting condition is $M$-generic.

Let $D\in M$ be dense. Starting below any extension of the enlarged condition take a further extension $r\in D$. Let $`r_0`$ consist of the marked points of $r$ in $M$ with their colors, and the side models of $r$ in $M$. This is a condition in $M$. Indeed, the separating model for two old points must be strictly below $`M_0`$, since $`M_0`$ and all models above it contain both points. Membership in a countable elementary model of another countable model implies inclusion.

Write $Z$ for the remaining domain points of $r$, in increasing order when treated as a tuple. If there are none, $`r_0`$ still has a witness in $D$ with exactly its marked points, namely $r$ in the universe. By elementarity choose such a witness extending $`r_0`$ in $D\cap M$. Its extra side models lie in $`M_0`$ and the union with $r$ is a condition.

Otherwise, in $M$ form the set $T$ of increasing tuples of length $|Z|$ from $X$ above the old marked points which, with the color list of $Z$, give precisely the additional marked points and colors of some extension of $`r_0`$ in $D$. Only the finite color list is needed as a parameter. This set belongs to $`M_0`$ by the size choice of $\theta$, even if $D$ itself is too large for $H(\theta)$. The tuple enumerating $Z$ belongs to $T$, witnessed by $r$.

Call a tuple of full length good if it is in $T$. Going backwards, call a shorter prefix good if it has uncountably many good one-step extensions. Every prefix of $Z$ is good. Indeed, given goodness up to the next point of $Z$, take a side model separating the current prefix from that point, using $`M_0`$ for the empty prefix. For a nonempty prefix the separating model is above $`M_0`$. It contains the prefix, $T$ and the finite recursion defining goodness. If the set of good next points were countable, all its members would be in that model, contrary to separation. This proves the backward induction.

Now build a good tuple in $M$ forwards. The set $S$ of possible good next points is uncountable and belongs to $M$. Use the avoidance assertion with this $S$, the fixed external set $Z$, and $B$ consisting of the old marked points and all the points already chosen. The resulting tuple has a witness $q\in D\cap M$ extending $`r_0`$. The union of $q$ and $r$ is a condition. All side models of $q$ are elements of $`M_0`$, the lower part of the chain of $r$ is included in that of $q$, and $`M_0`$ separates the two new parts. A triple using a new point of $q$ and an external point of $r$ was excluded at the last step choosing a new point of $q$ in that triple. All remaining triples are handled within the respective conditions. This proves predensity of $D\cap M$ below the enlarged condition, hence properness.

The proper forcing axiom applied to the $`\aleph_1`$ dense sets of unboundedness gives a proper countable coloring on an unbounded subset of $X$. Some color class is uncountable and independent. This proves the theorem by contraposition.

## Remaining obstruction

For [8/C](LOWER-LINKS.md), a counterexample under the proper forcing axiom must therefore exhibit either the repeated directional splits described there, or a subsystem with the pair covers here inside every uncountable subset. The second possibility does not immediately give a Pasch. Two triples using the same covering pair share two points. The [previous repeated-pair proof](T6-INDEPENDENCE.md) cannot replace that intersection by a singleton.

Written argument using a countable-model side condition, in the spirit of [Abraham, Cummings and Smyth](https://www.math.cmu.edu/users/jcumming/papers/polyx_revised_dec2006.pdf). The choice inside the model treats a finite union of links and the exceptional covering pairs separately. Self-checked, with no independent review or Lean verification.
