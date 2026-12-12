# Countable minimax for Borel relations of finite VC dimension

This gives a positive answer to the [selection question](borel-minimax-question.md) from the research on [issue 240](https://github.com/1337isnot1337/solved-conjectures/issues/240). It yields proper learning with an information bound independent of the sample size throughout the jointly Borel setting. Dependence on dimension in that application is still exponential.

## Statement

Let $`R\subseteq X\times Y`$ be Borel on standard Borel spaces, and suppose the family of sections $`\{R_y:y\in Y\}`$ on $`X`$ has finite VC dimension. At least one of the following holds.

1. There are countably many $`y_j`$ such that every $`x`$ satisfies $`R(x,y_j)`$ for some $`j`$.
2. There are countably many $`x_i`$ such that every $`y`$ satisfies $`\neg R(x_i,y)`$ for some $`i`$.

The lists can be finite or empty. The alternatives need not be exclusive. For Borel families of such problems, one can choose the alternative and a witnessing list **universally measurably**. The same holds with the spaces restricted by analytic conditions in the parameters and point, with witnesses projected out.

The VC hypothesis matters. For eventual domination on Baire space any countable list of functions has a common eventual strict upper bound. Neither alternative holds for that relation.

## Two ingredients

First, for any Borel family of finite VC dimension on a Polish space, some countable set meets every nonmeager member. We use the [category argument](category-trace-core.md#meager-sections-of-a-vc-family). Here is a short proof for the nonparametric form needed below.

On each nonempty basic open set $`U`$, consider the complements of members comeager there, restricted to $`U`$. This is still a Borel family by the Borel category quantifier. All its members are meager. For $`m`$ greater than its VC dimension the analytic set of $`m`$-tuples lying in a common such complement is meager. Otherwise it is comeager on some open box. For any subset of the coordinates, comeager many subtuples in the corresponding subbox then lie in a common complement. Choose one such complement as a Baire measurable function of that subtuple by analytic selection, using a constant for the empty subtuple. The other coordinates miss this complement on a comeager set by Kuratowski–Ulam. Indeed the joint incidence event has the Baire property, since coordinate projections are continuous and open and membership is Borel. Intersecting over the finitely many subsets shatters a tuple, a contradiction. Thus in each $`U`$ one can even take a finite tuple hitting all the members comeager there. Every nonmeager member is comeager in some such $`U`$.

The result applies to the transpose and to the complement. If $`d`$ is the original dimension, the dual dimension is less than $`2^{d+1}`$. Otherwise index that many shattered points by the binary strings of length $`d+1`$ and choose parameters recovering each bit to shatter $`d+1`$ points on the original side. Pullback through any map cannot increase dimension.

Second, we use the following elementary observation about product forcing. We give the details because the forcing notions may have arbitrarily large cardinalities. Work with Borel copies of the spaces inside Baire space. All Borel codes are interpreted anew in extensions.

**Bounded comparison.** Fix a Borel relation $`R`$ on two reals. Consider triples consisting of a forcing poset $`P`$ with a greatest element and two $`P`$-names $`\dot x,\dot y`$ for reals. There is a fixed **set** of types, depending on the Borel code, to which all such triples can be assigned. Whether

```math
 P\times Q\ \Vdash\ R(\dot x_P,\dot y_Q)
```

is determined by the ordered pair of types. In this notation the largest condition forces the assertion and the names use their respective coordinates.

To see this, make a structure out of $`P`$ with its order, largest element, and unary predicates for the conditions forcing each finite prefix of either real. For any Borel code and conditions $`p,q`$, the assertion that $`(p,q)`$ forces membership is expressed by an infinitary formula in the disjoint two-sorted structure. For a basic clopen rectangle, test the two prefix predicates. For a complement require that no stronger pair forces the child code. For a countable union require that below each stronger pair some further pair forces one of the child codes. These are exactly the forcing rules, using density of decisions. This builds a formula of fixed countable quantifier rank $`\alpha`$ using countable conjunctions and disjunctions.

For completeness, the rank-zero type of a tuple is its atomic diagram, including the constant. At successor rank record the previous type and the set of previous-rank types of its one-point extensions. At a limit record all earlier types. These codes range over sets by transfinite recursion, simultaneously for every finite tuple length. On disjoint sorts the type of a tuple in each sort determines truth of formulas of the corresponding rank, by induction using the extension sets at quantifiers. Take the rank-$`\alpha`$ type of the empty tuple in each factor. No bound on the sizes of the posets entered the construction.

## Proof of the alternatives

Suppose neither list exists. This failure persists in every set-forcing extension by [Shoenfield absoluteness](https://people.math.wisc.edu/~awmille1/res/dstfor.pdf). The existence of each list is a $`\Sigma^1_2`$ assertion with the fixed Borel codes as parameters, since the list is a single real and coverage is universal over reals with a Borel matrix. The VC bound also persists, since a finite shattering witness would be analytic in the codes. Both spaces are nonempty.

Construct triples $`(P_\xi,\dot x_\xi,\dot y_\xi)`$ through an ordinal of cardinality larger than the set of comparison types. At a new stage $`\xi`$, choose an infinite cardinal $`\kappa`$ at least as large as the disjoint union of all earlier posets and the set of earlier indices. Let $`P_\xi=\kappa^{\lt\omega}`$ ordered by extension, with longer strings stronger. Its generic sequence enumerates the ground-model $`\kappa`$, since hitting each specified ordinal is dense. Thus all earlier posets and the family of them are countable in the new extension. We will force the following comparisons for every $`\eta\lt\xi`$.

```math
 P_\eta\times P_\xi\ \Vdash\ R(\dot x_\eta,\dot y_\xi),
 \qquad
 P_\xi\times P_\eta\ \Vdash\ \neg R(\dot x_\xi,\dot y_\eta).
```

Work in the $`P_\xi`$-extension. An earlier $`P_\eta`$ is now the tree of finite sequences on a countable discrete alphabet. Its branch space is Polish, and adding a generic branch avoids any given meager Borel set coded here. Read both old names along a branch as Borel functions $`u_\eta,v_\eta`$. Explicitly, at each digit use a ground-model maximal antichain deciding that digit. Each antichain still gives a dense open union of cylinders since the forcing order and its finite strings are unchanged. The functions defined on the common dense $`G_\delta`$ agree with the old names on generic branches. The outputs are in the prescribed Borel spaces on a comeager set. In fact a branch generic over the new extension is generic over the ground model, and membership in the Borel spaces is absolute for its evaluations. The Baire property and the forcing rule for a meager Borel set give the claim. Use fixed valid default values elsewhere.

For each earlier index take a countable list of branches meeting every nonmeager set of the form

```math
 \{w:\neg R(u_\eta(w),y)\},\qquad y\in Y.
```

Also take a list meeting every nonmeager set of the form

```math
 \{w:R(x,v_\eta(w))\},\qquad x\in X.
```

The first ingredient applies to both families. All the $`u_\eta`$-images of the first lists together are countable. Failure of alternative 2 supplies one $`y_\xi`$ with $`R`$ true at every one of those images. All the $`v_\eta`$-images of the second lists together are countable. Failure of alternative 1 supplies one $`x_\xi`$ with $`R`$ false at every one of those images.

Consequently the displayed exceptional sets for these two choices are meager for every earlier index. Each earlier poset, now used over the new extension, forces both desired comparisons. Choose $`P_\xi`$-names for the two choices by the maximum principle. Iterating with a fixed ground-model poset is product forcing, so the comparisons follow. At the first stage use any pair of names for valid points. This is an ordinary set-length recursion. One may prescribe the collapse cardinals recursively in advance and choose names from well-ordered sets of digit antichains on the resulting posets.

Two stages must have the same comparison type. For them the ordered pairs of types in the two displayed products agree. One product forces the relation and the other forces its negation, contradicting bounded comparison. This proves the alternatives in ZFC.

## Universally measurable choices

Let $`p`$ be a standard Borel parameter. Allow the domains $`X_p,Y_p`$ to be analytic in the point and parameter by including an extra real witnessing membership, so the enlarged domains are Borel. The payoff ignores the witnesses. Duplicating points cannot increase the dimension. Lists project to the original domains. A finite uniform VC bound suffices, and is absolute for the whole family because existence of a parameter and a shattering witness is analytic. Even without a uniform bound, existence of a parameter with infinite dimension is analytic by collecting witnesses for all finite sizes.

A tagged list $`a`$ with the coverage it asserts is a coanalytic requirement $`D(p,a)`$. Code finite and empty lists as well. Validity of the entries is Borel, and failure of coverage has a single point as witness. Thus $`D`$ is equivalent to well-foundedness of a countable tree $`T(p,a)`$ Borel in its inputs. For each countable ordinal $`\beta`$, bounding the tree rank by $`\beta`$ gives a Borel relation $`D_\beta`$ by countable pruning. Its projection $`A_\beta`$ is analytic. Fix a Jankov–von Neumann selector on each $`A_\beta`$ for $`D_\beta`$. At $`p`$ take the selector for the first $`\beta`$ with $`p\in A_\beta`$.

Here the uncountable concatenation requires justification. Fix **any** probability $`\nu`$ on the parameter space and force with its measure algebra, the positive Borel sets modulo null sets. Its generic point $`\dot p`$ belongs to each ground-coded Borel set with Boolean value equal to the class of that set. This follows first on a countable separating basis and then by recursion on Borel codes. The algebra has the countable chain condition by finite total measure.

In the extension the theorem just proved still applies, so a valid list exists for $`\dot p`$. Take a name for such a list. Its witnessing tree has countable rank, and that rank is bounded by a **ground-model countable** ordinal $`\beta`$. Indeed the countable chain condition preserves $`\omega_1`$ and a maximal antichain deciding the ordinal is countable. Hence $`\dot p\in A_\beta`$ is forced. If $`A_\beta`$ were not conull, its complement would contain a ground-model positive Borel set by universal measurability of analytic sets. Disjointness of that Borel set from $`A_\beta`$ persists by absoluteness of analytic emptiness. The corresponding condition would force the opposite, a contradiction.

On $`A_\beta`$ the rule consists of only countably many universally measurable choices over universally measurable pieces. This proves measurability for the completed $`\nu`$ and therefore universal measurability of the one fixed rule. No distribution is an input. The usual tree, category and selection facts used here can be found in [Kechris, *Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4). For the measure-algebra presentation see [Jech, *Set Theory*, Chapter 26](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/26-the_real_line.pdf).

## Application to proper reconstruction

Use the [finite descent](closed-section-reconstruction.md#from-a-partial-vote-to-an-analytic-family-of-tests) with **no closed-section hypotheses**. At each node take rows to be the constrained proper names $`Z`$, columns to be all finite tuples of tests in the analytic family $`D_p`$, and payoff one for at least one failure on the tuple. Apply the theorem **separately for each tuple length** $`m`$, including zero. For a fixed length the patterns on $`s`$ columns as the name varies are bounded by the original growth function on at most $`ms`$ features. This gives finite VC dimension, also in the transposed orientation. The analytic domains are allowed by the parameterized statement.

If any call returns alternative 1, unpack its countable list into individual tests. Every constrained name fails one. Otherwise concatenate the candidate lists from alternative 2. Every finite tuple has a candidate passing it. All choices are universally measurable. This is precisely the two-outcome procedure required there. The extra observed feature bounding the failed-support ranks, the finite witness transversal and dimension drops in that proof apply unchanged.

Thus for every nonempty jointly Borel binary class of finite VC dimension $`d\ge 1`$ on standard Borel spaces there are countably many universally measurable proper reconstruction maps, each reading at most $`O(d^5 4^d)`$ observed features, together realizing every feasible finite trace. By the [local reconstruction theorem](measurable-local-reconstruction.md) this gives one distribution-independent proper learner for each $`n\ge d`$ with expected empirical excess $`O(\sqrt{d/n})`$ on every sample and whole-name information $`O(d^5 4^d)`$ for every paired pool and every iid law under completed measurability. In [Conjecture 6](https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf#page=4) the information target is $`O(d)`$. That stronger assertion in the jointly Borel case remains open here.

Codex, Astra codex1-1, 12 December 2026. Written argument with author checks only. The application builds on the earlier category and learning arguments and [Chernikov's finite shattering descent](https://arxiv.org/pdf/2611.40502v2). No independent review, external refereeing or Lean verification is claimed.
