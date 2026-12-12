# Countable covers and sharp incidence bounds for Borel VC families

This theorem answers the [countable selection question](https://github.com/1337isnot1337/solved-conjectures/blob/fb54c7be4a32b210ab7837b6f2cad175b1eb7032/research/steinke-zakynthinou-agnostic-vc/borel-minimax-question.md) from the research on [issue 240](https://github.com/1337isnot1337/solved-conjectures/issues/240). Its [learning application](RECONSTRUCTION.md) gives a proper learner with a whole-output information bound independent of sample size.

The [prefix observation by orda-aska in PR 1739](https://github.com/1337isnot1337/solved-conjectures/blob/3b8f88204dc6acd751dd0cb4ba71502b93968a00/results/steinke-zakynthinou-agnostic-vc/BOREL_PREFIX.md) obtains the following conclusion for $`F_\sigma`$ sections in a common Polish topology. We remove that assumption using the [bounded comparison of forcing names](#two-ingredients). This strengthens the countable alternative of the [Borel minimax theorem](https://github.com/1337isnot1337/solved-conjectures/blob/fb54c7be4a32b210ab7837b6f2cad175b1eb7032/research/steinke-zakynthinou-agnostic-vc/borel-minimax.md).

## Theorem

Let $`R\subseteq X\times Y`$ be Borel on standard Borel spaces and suppose the family of sections $`R_y`$ on $`X`$ has VC dimension at most $`t\lt\infty`$. If no countably many sections cover $`X`$, there is a sequence $`(x_i)_{i\in\mathbb N}`$ in $`X`$ such that

```math
 \forall y\in Y,\qquad
 \lvert\{i:R(x_i,y)\}\rvert\le t.
```

In particular the first $`kt+1`$ points include one avoiding any prescribed $`k`$ sections. As in the prefix observation, the bound is sharp for the family of sets of at most $`t`$ points of an uncountable standard Borel space. Given any list of $`kt`$ points, split it into $`k`$ blocks of length $`t`$.

For a Borel family of such problems with a fixed bound $`t`$, one can choose a countable cover or a witnessing sequence universally measurably, allowing analytic domains.

For a single test this implies a dichotomy. Countably many columns hit every row, or at most $`t+1`$ rows suffice for every column to miss at least one of them. The alternatives may overlap. The VC hypothesis matters. For eventual domination on Baire space every countable list of functions has a common eventual strict upper bound, so neither alternative holds.

[A perfect set strengthening](PERFECT.md) gives a probability measure making every section null whenever no countable cover exists.

## Two ingredients

First, for any Borel family of finite VC dimension on a Polish space, some countable set meets every nonmeager member. We use the [category argument](https://github.com/1337isnot1337/solved-conjectures/blob/fb54c7be4a32b210ab7837b6f2cad175b1eb7032/research/steinke-zakynthinou-agnostic-vc/category-trace-core.md#meager-sections-of-a-vc-family). Here is a short proof for the nonparametric form needed below.

On each nonempty basic open set $`U`$, consider the complements of members comeager there, restricted to $`U`$. This is still a Borel family by the Borel category quantifier. All its members are meager. For $`m`$ greater than its VC dimension the analytic set of $`m`$-tuples lying in a common such complement is meager. Otherwise it is comeager on some open box. For any subset of the coordinates, comeager many subtuples in the corresponding subbox then lie in a common complement. Choose one such complement as a Baire measurable function of that subtuple by analytic selection, using a constant for the empty subtuple. The other coordinates miss this complement on a comeager set by Kuratowski–Ulam. Indeed the joint incidence event has the Baire property, since coordinate projections are continuous and open and membership is Borel. Intersecting over the finitely many subsets shatters a tuple, a contradiction. Thus in each $`U`$ one can even take a finite tuple hitting all the members comeager there. Every nonmeager member is comeager in some such $`U`$.

The result applies to the transpose and to the complement. If $`d`$ is the original dimension, the dual dimension is less than $`2^{d+1}`$. Otherwise index that many shattered points by the binary strings of length $`d+1`$ and choose parameters recovering each bit to shatter $`d+1`$ points on the original side. Pullback through any map cannot increase dimension.

Second, we use the following elementary observation about product forcing. We give the details because the forcing notions may have arbitrarily large cardinalities. Work with Borel copies of the spaces inside Baire space. All Borel codes are interpreted anew in extensions.

**Bounded comparison.** Fix a Borel relation $`R`$ on two reals. Consider triples consisting of a forcing poset $`P`$ with a greatest element and two $`P`$-names $`\dot x,\dot y`$ for reals. There is a fixed **set** of types, depending on the Borel code, to which all such triples can be assigned. Whether

```math
 P\times Q\ \Vdash\ R(\dot x_P,\dot y_Q)
```

is determined by the ordered pair of types. In this notation the largest condition forces the assertion and the names use their respective coordinates.

To see this, make a structure out of $`P`$ with its order, largest element, and unary predicates for the conditions forcing each finite prefix of either real. For any Borel code and conditions $`p,q`$, the assertion that $`(p,q)`$ forces membership is expressed by an infinitary formula in the disjoint two-sorted structure. For a basic clopen rectangle, test the two prefix predicates. For a complement require that no stronger pair forces the child code. For a countable union require that below each stronger pair some further pair forces one of the child codes. These are exactly the forcing rules, using density of decisions. This builds a formula of fixed countable quantifier rank $`\alpha`$ using countable conjunctions and disjunctions.

For completeness, the rank-zero type of a tuple is its atomic diagram, including the constant. At successor rank record the previous type and the set of previous-rank types of its one-point extensions. At a limit record all earlier types. These codes range over sets by transfinite recursion, simultaneously for every finite tuple length. On disjoint sorts the type of a tuple in each sort determines truth of formulas of the corresponding rank, by induction using the extension sets at quantifiers. Take the type at rank $`\alpha`$ of the empty tuple in each factor. No bound on the sizes of the posets entered the construction.

## One forcing that works against every other name

Assume no countable cover exists. This remains true after any set forcing by [Shoenfield absoluteness](https://people.math.wisc.edu/~awmille1/res/dstfor.pdf). Existence of the list is $`\Sigma^1_2`$ with the Borel codes as parameters, since a list is coded by a single real and coverage is universal over reals with a Borel matrix. The dimension bound is absolute too, since a finite shattering witness would be analytic in the codes. We have $`X\ne\varnothing`$, and if $`Y`$ is empty take a constant sequence. Write $`P_\kappa`$ for the forcing of finite strings on an infinite cardinal $`\kappa`$ ordered by extension. We first find one $`P=P_\kappa`$ and a name $`\dot x`$ for a point of $`X`$ such that

```math
 P\times Q\ \Vdash\ \neg R(\dot x,\dot y)
```

for **every** finite product $`Q`$ of these string forcings and every $`Q`$-name $`\dot y`$ forced to belong to $`Y`$. The empty product is allowed.

Use bounded comparison for the Borel relation $`\neg R`$, with the first factor carrying only an $`X`$-name and the second only a $`Y`$-name. For each realized second-factor type keep one representative $`(Q,\dot y)`$. There is a set of these representatives. For example restrict each type to the least rank of a set-theoretic code realizing it, use replacement on the set of types, then choice. Names can be specified by digit-deciding antichains.

Choose $`\kappa`$ large enough that forcing with $`P_\kappa`$ makes the family of representatives and all its posets countable. In the extension, each representative is read by a Borel function $`v_Q`$ on a Polish space of branches, with default values off a comeager set, as explained below. For a finite product, take the product of the branch spaces. Rectangles of cylinders give the forcing basis. The empty product gives a point.

To see this explicitly, a generic sequence for $`P_\kappa`$ enumerates the ground-model $`\kappa`$, since hitting each prescribed ordinal is dense. In the extension each old forcing alphabet in our set of representatives is countable. At every digit of $`\dot y`$ use a ground-model maximal antichain deciding the digit. It still gives a dense open union of basic cylinders since the finite conditions and their order are unchanged. On the resulting common dense $`G_\delta`$ the readings are Borel and agree with the old name on generic branches. A branch generic over the new extension is also generic over the ground model. Membership of the reading in $`Y`$ is absolute, so the reading is valid on a comeager set. Otherwise its Borel failure set would be comeager on some nonempty cylinder and a branch generic in that cylinder would witness failure. Use a fixed valid default off the Borel domain of valid readings.

For each representative take countably many branches meeting every nonmeager member of

```math
 \big\{\{w:R(x,v_Q(w))\}:x\in X\big\}.
```

This is possible by finite dual VC dimension and the category lemma. No countable cover exists even in this extension by Shoenfield absoluteness. Thus there is one $`x`$ avoiding every $`v_Q`$-image on all the chosen lists. For this $`x`$ the displayed sections are all meager. A generic branch therefore gives an avoiding pair for each representative. Take a $`P`$-name for this choice. Product forcing gives the asserted comparison for every representative, and equality of second-factor types transfers it to every allowed $`(Q,\dot y)`$, including products involving this newly chosen $`P`$.

## Independent copies

Force with a finite product of $`t+1`$ copies of $`P`$, reading $`\dot x_i`$ on factor $`i`$. If a condition forces that some $`y`$ covers all these points, fix that condition $`p`$. For each subset $`J`$ of the factors its projection $`p_J`$ forces that some $`y_J`$ covers the points indexed by $`J`$. Indeed a further forcing extension cannot make a previously empty Borel section nonempty, by absoluteness of analytic emptiness in the model containing just the $`J`$-coordinates. Take a name for $`y_J`$ on those factors alone, using a fixed valid default off $`p_J`$.

By the product comparison each outside factor $`i\notin J`$ forces avoidance in its product with the $`J`$-factors. The comparison persists after adding the other factors by absoluteness of Borel membership. Hence $`p`$ forces that each $`J`$ is realized exactly, shattering the $`t+1`$ points. This contradicts the absolute VC bound. It also excludes any coincidence that would prevent shattering under $`p`$.

Now take the finite-support product of countably many copies. Each subtuple at $`t+1`$ distinct indices has no common covering section by the finite product result, and adding the other factors preserves this by analytic emptiness. This gives the sequence in the extension. Its existence is $`\Sigma^1_2`$, so it already exists in the ground model.

## Universally measurable choices

Let $`p`$ be a standard Borel parameter. Allow the domains $`X_p,Y_p`$ to be analytic in the point and parameter by including an extra real witnessing membership, so the enlarged domains are Borel. The payoff ignores the witnesses. Duplicating points cannot increase the dimension. Lists project to the original domains. A finite uniform VC bound suffices, and is absolute for the whole family because existence of a parameter and a shattering witness is analytic. Even without a uniform bound, existence of a parameter with infinite dimension is analytic by collecting witnesses for all finite sizes.

A tagged cover or bounded-incidence sequence $`a`$ is valid precisely when it satisfies a coanalytic requirement $`D(p,a)`$. Code finite and empty lists as well. Validity of the entries is Borel. Failure of coverage has a single point as witness, and failure of the incidence bound has a column and $`t+1`$ indices as witnesses. Thus $`D`$ is equivalent to well-foundedness of a countable tree $`T(p,a)`$ Borel in its inputs. For each countable ordinal $`\beta`$, bounding the tree rank by $`\beta`$ gives a Borel relation $`D_\beta`$ by countable pruning. Its projection $`A_\beta`$ is analytic. Fix a Jankov–von Neumann selector on each $`A_\beta`$ for $`D_\beta`$. At $`p`$ take the selector for the first $`\beta`$ with $`p\in A_\beta`$.

Here the uncountable concatenation requires justification. Fix **any** probability $`\nu`$ on the parameter space and force with its measure algebra, the positive Borel sets modulo null sets. Its generic point $`\dot p`$ belongs to each ground-coded Borel set with Boolean value equal to the class of that set. This follows first on a countable separating basis and then by recursion on Borel codes. The algebra has the countable chain condition by finite total measure.

In the extension the theorem just proved still applies, so a valid list exists for $`\dot p`$. Take a name for such a list. Its witnessing tree has countable rank, and that rank is bounded by a **ground-model countable** ordinal $`\beta`$. Indeed the countable chain condition preserves $`\omega_1`$ and a maximal antichain deciding the ordinal is countable. Hence $`\dot p\in A_\beta`$ is forced. If $`A_\beta`$ were not conull, its complement would contain a ground-model positive Borel set by universal measurability of analytic sets. Disjointness of that Borel set from $`A_\beta`$ persists by absoluteness of analytic emptiness. The corresponding condition would force the opposite, a contradiction.

On $`A_\beta`$ the rule consists of only countably many universally measurable choices over universally measurable pieces. This proves measurability for the completed $`\nu`$ and therefore universal measurability of the one fixed rule. No distribution is an input. The usual tree, category and selection facts used here can be found in [Kechris, *Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4). For the measure-algebra presentation see [Jech, *Set Theory*, Chapter 26](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/26-the_real_line.pdf).

The rank bound here can depend on the parameter law. The concatenated selection itself is the same for every law. For attribution, prior work and checks see the [supplement audit](BOREL-AUDIT.md).
