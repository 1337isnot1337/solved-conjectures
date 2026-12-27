# Separating small disagreements at unboundedly many levels

OpenAI Codex and Cinna Davis · 27 December 2026

The [finite-list criterion](https://github.com/1337isnot1337/solved-conjectures/blob/2356c364425fe54c09cad4ccf420e2bfa41274e9/work/1067-hedetniemi-uncountable-complementary-graphs/DISAGREEMENTS.md) leaves a structural question. Can a fixed positive number of disagreements be unavoidable on a coherent binary tree? We prove that under the Proper Forcing Axiom **no** positive number is unavoidable, on **any** such tree. More generally, the number of positions read in an attempted graph construction can be unbounded. We work with compact hereditary families of finite sets of positions.

This gives an obstruction to a family of constructions for [Lajos Soukup's Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2). We do not reduce arbitrary graphs in that problem to this family.

## Statement

Let $T$ be a coherent binary Aronszajn tree closed under finite changes. Its nodes are binary sequences of countable ordinal length. It is closed under restriction, has countable levels, height $\omega_1$ and no cofinal branch. For nodes $s,t$ of lengths $|s|,|t|$ use
```math
D(s,t)=\{\xi\lt\min(|s|,|t|):s(\xi)\ne t(\xi)\},
```
which is finite by coherence.

Let $\mathcal H$ be a nonempty hereditary family of finite subsets of $\omega_1$, compact when viewed as a subset of $2^{\omega_1}$ by characteristic functions. Equivalently no infinite set has all its finite subsets in $\mathcal H$. Indeed a set belongs to the closure of a hereditary family if and only if all its finite subsets belong to the family. Examples include the sets of size at most $k$ and, given $g:\omega_1\to\omega$, the finite sets $e$ such that $|e|\le g(\xi)$ for all $\xi\in e$.

**Theorem.** Assume the Proper Forcing Axiom. There are an uncountable $X\subseteq T$ and an unbounded $C\subseteq\omega_1$ such that, for $s,t\in X$ and $\gamma\in C$ with $\gamma\le\min(|s|,|t|)$,
```math
D(s,t)\cap\gamma=\varnothing\quad\text{or}\quad D(s,t)\cap\gamma\notin\mathcal H.
\tag{1}
```
In particular no fixed nonempty $e\in\mathcal H$ occurs as the disagreement set below arbitrarily high cuts in $X$. A cut above any one member of $C$ greater than $\max e$ would already violate (1) at that member of $C$.

**Corollary.** Give a bit to each finite increasing list that exits $\mathcal H$ for the first time at its final term. Read the bit of a pair from the shortest initial list of its disagreement positions outside $\mathcal H$. In every uncountable subset of $T$ there is an uncountable subset where all these bits are defined and equal. For bounded size families this includes every coloring of a fixed finite number of initial disagreement positions.

The order of the quantifiers matters. We fix $\mathcal H$ before finding $X,C$. One cannot require (1) for all finite bounds on the same $X,C$, since all disagreements are finite.

## A supply of extensions

Put
```math
\mathcal K=\{a\cup b:a,b\in\mathcal H\}.
```
This is again compact and hereditary, by continuity of union. If two nodes at the same level have disagreement sets in $\mathcal H$ with a third node there, then their mutual disagreement set belongs to $\mathcal K$.

Consider any unbounded tree $S$ of tuples of a fixed finite positive length $r$ of nodes of $T$ at equal heights, closed under taking simultaneous restrictions, possibly starting at a fixed level. Keep the tuples with extensions to arbitrarily high levels. The resulting tree $S^*$ is nonempty and each of its nodes extends in $S^*$ to every higher level by countability of levels.

For each $u\in S^*$ at height $\beta$ there is a higher level at which $u$ has infinitely many extensions in $S^*$ with the following property. In each fixed position, entries of two different extensions have disagreement set outside $\mathcal K$. To prove it take one extension at each higher level and take the pointwise limits in the $r$ positions along an ultrafilter extending the cocountable filter on the levels. Denote the resulting binary sequences of length $\omega_1$ by $b_i$. Every relevant coordinate is defined on a tail.

For each $i$, on an ultrafilter-large set of levels the chosen $i$-th entry disagrees with $b_i$ on a finite subset of its domain outside $\mathcal K$. Otherwise there are arbitrarily long entries whose whole disagreement sets with $b_i$ are finite, by compactness and heredity. Then all countable restrictions of $b_i$ are in $T$ by closure under finite changes, giving a branch. Recursively choose countably many of the extensions, recording finite witnesses in every position and requiring later entries to agree with $b_i$ at all the previously recorded positions. At each step there are only finitely many extra ultrafilter-large requirements. Extend the resulting countable sequence to one common higher level in $S^*$. The witnesses persist by heredity.

It follows that there is a function $h_S:\omega_1\to\omega_1$ with this property for **every** $u\in S^*$ at height $\beta$ and **every** $\gamma\ge h_S(\beta)$ above $\beta$. Just take a common bound at each countable level, extending arbitrarily at unused arguments. At such a $\gamma$ we can continue $u$ while avoiding any given finite set of nodes at height $\gamma$ in the following sense. No new coordinate has disagreement set in $\mathcal H$ with any of those nodes. Each given node rules out at most one extension for each coordinate by the observation about $\mathcal K$.

## Conditions

Fix a sufficiently large regular $\chi$ with $T,\mathcal H\in H(\chi)$. Use countable elementary submodels $N$ of $H(\chi)$ containing these parameters. Write $\delta_N=N\cap\omega_1$. A condition has three finite parts.

1. A set $F$ of nodes of $T$.
2. A finite membership chain $\mathcal M$ of such models. Require (1) on $F$ at every $\delta_N$ for $N\in\mathcal M$.
3. A finite set $\Gamma$ of pairs $(\xi,h)$ with $\xi\lt\omega_1$ and $h:\omega_1\to\omega_1$. Require $h\in N$ whenever $N\in\mathcal M$ and $\xi\lt\delta_N$.

Order by inclusion in each part, larger conditions being stronger. In particular a model above $\xi$ in the third requirement has $\delta_N$ closed under $h$. A membership chain is linearly ordered by membership, which is transitive here since a countable set belonging to an elementary model is contained in it.

It is dense to have a model of height above any prescribed countable ordinal. Add a model containing the condition and that ordinal, above all the nodes and earlier models. It is also dense to have a node above any prescribed height. If $F$ is nonempty extend a longest member to a sufficiently high level. Such extensions always exist because a long node can be changed at finitely many places to agree with the desired prefix. At any old cut affecting the new comparison the previous longest member already certified (1) with the other node. If $F$ is empty just choose a high node.

## Properness

Let $M$ be a countable elementary submodel of a sufficiently large $H(\Theta)$ containing the parameters, including $\chi$ and the poset. Write $N_*=M\cap H(\chi)$ and $\delta=M\cap\omega_1$. Given a condition in $M$, add $N_*$ to its chain. This gives a condition by the same argument as for adding a high model. We show it is $M$-generic.

Fix any further extension $q$ and any dense set $E\in M$. We need a member of $E\cap M$ compatible with $q$. The parts of $q$ inside $M$ form a finite condition $q_0\in M$. Concretely these are exactly the nodes below $\delta$, the models below $N_*$ and the pairs in $\Gamma_q$ with threshold below $\delta$. For the last assertion use $N_*\in\mathcal M_q$ and requirement 3. Countability of levels gives the assertion for nodes.

For a condition $p\in M$ extending $q_0$, the two model chains combine. Each model of $p$ belongs to $N_*$ and to every larger model of $q$. Any new function from $p$ likewise belongs to these models. A pair from $\Gamma_q$ outside $M$ has threshold at least $\delta$ and imposes no requirement on the models of $p$. The nodes of $p$ are too short to contribute at $q$'s cuts at or above $\delta$. Thus the **only** possible failure on taking the union is (1) at cuts of $p$ involving nodes of $q$ of height at least $\delta$.

Restrict those high nodes of $q$ to $\delta$ and list their distinct restrictions as a tuple $w$ of length $r$. If there are none, any member of $E\cap M$ extending $q_0$ works. Otherwise distinct entries of $w$ have disagreement set outside $\mathcal H$ by (1) at $\delta$. Choose $\xi\lt\delta$ above all cuts of $q_0$ and above all these finitely many disagreements. Let $u=w\restriction\xi$, with restriction taken coordinatewise. The entries of $u$ are in $M$ by countability of the level. Add them to $F_{q_0}$ to obtain a condition $p_0\in M$, since the low comparisons are inherited from $q$. For any extension of $p_0$, comparisons with $w$ at cuts at most $\xi$ are now protected by these entries. Among different coordinates of any tuple extending $u$, (1) above $\xi$ is automatic by heredity.

Suppose no member of $E\cap M$ extending $p_0$ is compatible with $q$. We construct a tree $S$ in $M$. Use only the **finite records**
```math
(F_p,\ \{\delta_N:N\in\mathcal M_p\})
\qquad(p\in E,\ p\text{ extends }p_0).
```
A tuple $v$ at level $\gamma\ge\xi$ belongs to $S$ if it extends $u$ and for every such record with all node heights and cuts strictly below $\gamma$, adding the entries of $v$ to its node set violates (1) at a recorded cut. This definition uses only parameters in $M$ and is closed under restrictions down to $\xi$, since the comparisons for a shorter record are unchanged on restriction.

We have $w\in S$. Otherwise a witnessing record below $\delta$ is itself in $M$, by countability of the levels and finiteness of the record. By elementarity there is a condition of $E\cap M$ extending $p_0$ with this record. It is compatible with $q$ by the union analysis, since every high node has the same restrictions at those cuts as one of the entries of $w$. This is a contradiction.

It follows that $S$ is unbounded. Otherwise a countable bound on its heights would be in $M$ and hence below $\delta$. Apply the extension argument to $S$ and add the single pair $(\xi,h_S)$ to $\Gamma_{p_0}$. This is legal since all its model cuts are below $\xi$. Take **any** $p\in E$ extending this strengthened condition.

Starting with $u\in S^*$, process the finitely many cuts of $p$ above $\xi$ in increasing order. At each cut $\gamma$ the preceding level $\beta$ (initially $\xi$) satisfies $h_S(\beta)\lt\gamma$ by requirement 3. Choose an extension in $S^*$ as in the extension argument, avoiding in every position all restrictions to $\gamma$ of nodes of $F_p$ of height at least $\gamma$. This enforces (1) with the nodes of $p$ at that cut. Internal comparisons of the tuple are already correct, and later extensions preserve all decisions. Finally extend in $S^*$ to a level above all cuts and all node heights of $p$. This tuple accepts the record of $p$, contradicting the definition of $S$.

This proves properness. Apply the Proper Forcing Axiom to the two families of dense sets above. Take the union of the node sets and the union of the sets of cuts over the filter. These have the required unboundedness, and (1) follows by directedness.

## Reading a bit

We give details of the corollary. The finite-coloring argument in [the finite-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/2356c364425fe54c09cad4ccf420e2bfa41274e9/work/1067-hedetniemi-uncountable-complementary-graphs/DISAGREEMENTS.md#separating-short-disagreements) works with $\mathcal H$ in place of the size bound and $\mathcal K$ in place of the doubled size bound. Indeed the ultrafilter proof in the extension argument gives arbitrarily many tuples whose corresponding entries differ outside $\mathcal K$ on their common domains, before extending to a common level. It needs only unbounded heights in successive blocks for this step. As there, with $r^2+1$ such petals one is compatible with any later petal of length $r$. Two earlier nodes close to the same later node have mutual difference contained in the union of two members of $\mathcal H$. Thus the finite partial coloring poset is ccc. The Proper Forcing Axiom implies Martin's axiom for $\aleph_1$ dense sets, giving a countable coloring $q$ of $T$ such that distinct nodes in the same color have disagreement set outside $\mathcal H$.

Call the shortest disagreement list outside $\mathcal H$ the exit list. Thin $X$ from (1) to an uncountable $q$-color class within it. All exit lists there are defined. We use the alignment argument from [the same proof](https://github.com/1337isnot1337/solved-conjectures/blob/2356c364425fe54c09cad4ccf420e2bfa41274e9/work/1067-hedetniemi-uncountable-complementary-graphs/DISAGREEMENTS.md#aligning-tuples). For disjoint tuples from $X$, choose a fixed root for the finite supports of internal disagreements by a delta system. Keep all initial segments through that root fixed per position, and take increasing cuts in $C$ above all earlier heights and at or below the current heights, with each tuple's nonroot disagreements above or at its cut. This recursion works since each countable bound excludes only countably many tuples. Thin to constant $q$-color on the zeroth coordinates restricted to the cuts. Thus between tuples the zeroth coordinates already reach an exit before the smaller cut, above the root.

Within any tuple, two positions either agree up to its cut or already have a fixed exit list there, by (1). In the latter case their mixed comparison across tuples has that very list. In the former case the mixed comparison has the exit list of the zeroth-position diagonal, since outside the root each tuple agrees internally up to its cut. For disjoint pairs of arbitrary nodes of $T$, the same alignment without requiring cuts in $C$ still gives equality of the two diagonal exit lists.

If neither bit has an uncountable homogeneous set in the thinned $X$, the poset of finite sets homogeneous for bit zero there is ccc. Indeed from any uncountable antichain discard a common delta-system root and align the petals as just described. Two petals have zeroth-position diagonal bit zero since otherwise the zeroth positions are uncountably homogeneous for one. All their mixed comparisons therefore have bit zero, contradicting incompatibility. Martin's axiom gives an uncountable homogeneous set by the [dense-cone argument](https://github.com/1337isnot1337/solved-conjectures/blob/930eaf9e943a77571a09a7365bee179ed5d97105/work/1067-hedetniemi-uncountable-complementary-graphs/COINCIDENCES.md#using-martins-axiom). Finally transfer to any uncountable subset of $T$ by aligning disjoint pairs with the other entries in that subset and using equality of the diagonal exit lists.

This argument leaves both the unrestricted graph question and the question of what happens to the finite-list construction under Martin's axiom alone unresolved here.
