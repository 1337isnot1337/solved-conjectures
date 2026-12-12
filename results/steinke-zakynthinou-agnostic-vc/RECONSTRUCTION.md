# Proper reconstruction for all jointly Borel VC classes

Let $`H`$ be a nonempty standard Borel space of hypothesis names, $`X`$ a standard Borel space of features and $`e:H\times X\to\{0,1\}`$ jointly Borel of VC dimension at most $`d\ge1`$.

**Theorem.** There are countably many universally measurable maps to $`H`$, each reading at most $`O(d^5 4^d)`$ features, such that every feasible trace on every finite tuple is realized by the output of some map on some subtuple. This allows countable side information. It gives no finite bound on side bits.

The [selection and information proof](CELLS.md) consequently gives one distribution-independent proper randomized learner for each $`n\ge d`$ with expected empirical excess $`O(\sqrt{d/n})`$ on every sample and conditional mutual information $`O(d^5 4^d)`$ for the actual returned name under every iid law, with completed measurability. The [original question](https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf#page=4) asks for linear dependence on $`d`$.

## The two outputs of the countable minimax theorem

We use the finite shattering argument of [Chernikov, version 2, Lemmas 3.3, 3.5 and 3.8](https://arxiv.org/pdf/2611.40502v2#page=7). Its ordered decoder need not be measurable. We replace the global well-order step by countable tests or countable proper representatives.

Let $`Z\subseteq H`$ be specified by finitely many labeled feature constraints, and let $`D_p`$ be a family of signed tests $`(z,b)\in X\times\{0,1\}`$ analytic jointly in a standard Borel parameter $`p`$ and the test. The constraints defining $`Z`$ are included in the parameter. A name fails a test when $`e(h,z)\ne b`$. Apply the [incidence theorem](MINIMAX.md) to names in $`Z`$ as rows, tests in $`D_p`$ as columns and failure as the Borel relation.

The family of failure sets has VC dimension bounded by some $`t=t(d)`$. Indeed the unsigned sets have dimension less than $`2^{d+1}`$ by the dual bound. Adding complements at most doubles the growth function, still polynomial by Sauer's lemma. This applies to every restriction. The theorem gives a universally measurable choice between the following outputs.

1. A countable list of tests in $`D_p`$ such that every name in $`Z`$ fails a listed test.
2. A sequence of names in $`Z`$ such that every list of $`m`$ tests in $`D_p`$ is passed by some name among the first $`mt+1`$. Indeed the union of the failures excludes at most $`mt`$ indices.

A code witnessing that a listed test is in the analytic domain can be forgotten. This handles the partial vote domain below without any hypothesis on the Borel ranks of prediction sections.

## From a partial vote to an analytic family of tests

Fix a finite sample of distinct features $`B`$, a realizing name $`a\in Z`$ and $`r=\mathop{\mathrm{VC}}(Z|B)>0`$. Consider a tuple $`S=(S_1,\ldots,S_u)`$ of shattered $`r`$-subsets of $`B`$, with repetitions allowed. Say that bit $`b`$ is supported at $`z`$ if more than half the $`S_j`$ are shattered by the members of $`Z`$ predicting $`b`$ at $`z`$. This is an analytic predicate in the parameters since the witnesses are finite tuples of names. At every point of $`B`$ at least one bit is unsupported. Otherwise the two majorities intersect at an index $`j`$, giving shattering of $`S_j\cup\{z\}`$ with $`z\notin S_j`$, contrary to $`r`$.

Represent support by ill-foundedness of a rooted tree on the naturals, Borel in all arguments, by the usual tree representation of analytic relations. Denote that tree by $`T(z,b)`$, suppressing $`Z,S`$. Among all unsupported pairs on $`B`$, choose one $`(w,c)`$ of largest well-founded rank. This choice is used only in the existence proof. The decoder tries the anchor $`w`$ and bit $`c`$. Define

```math
 D_{Z,S,w,c}=\{(z,b):T(z,1-b)\text{ admits a root-preserving map into }T(w,c)
 \text{ sending children to children}\}.
```

The map need not be injective. Its existence is analytic even without a promise on the bound tree. When the bound is well-founded, the test means that the source is well-founded with rank at most that of the bound. One implication follows by induction up the source tree, and the other by choosing for each child a target child of at least the required rank. Thus every signed test in this family has an unsupported opposite bit, and **every sample point occurs** in a signed test in this family. This uses just one additional feature beyond the tuple $`S`$. It avoids assuming that feasibility of finite traces is Borel.

## The finite descent and the number of reads

Let $`C=C_{3.3}(d)=O(d2^d)`$ be the integer from Chernikov's Lemma 3.3 and put $`L=dC`$. That lemma is applied only on finite sets. In the current node assume that no candidate from the test construction for any $`S`$ of length at most $`C`$ and any anchor and bit as above realizes $`a|B`$. For each such $`S`$, fix one correct rank bound as above. We use a test only in the following case, since a sample point could have neither bit supported.

For a tuple $`S`$ for which every sample point supports its target bit, take one test at each sample point. The opposite is unsupported, and the only possible sign of the test there is the target bit. Alternative 2 would give the desired candidate. Hence alternative 1 holds, and we select **one** listed test failed by $`a`$. For every other tuple $`S`$ there is no need to select a test. Form a finite set $`Y`$ by adding to $`B`$ the features of these selected tests, at most one per tuple. The choices defining $`Y`$ are existential. All possible selected tests are on the decoder lists.

Index by all shattered $`r`$-subsets of $`B`$ with all their shattering witnesses from $`Z`$, keeping only one witness tuple for each subset and each pattern of the witnesses on $`Y`$. This is a finite nonempty index set. For each tuple of witnesses take the set of points of $`Y`$ where some witness disagrees with $`a`$. Chernikov's lemma gives either a transversal of at most $`L`$ points of $`Y`$, or a sequence of at most $`C`$ witness tuples in which, at every point of $`Y`$, a strict majority of tuples are unanimously correct.

The majority outcome would yield a tuple $`S`$ supporting the target bit throughout $`Y`$. Its failed test was therefore selected, but the opposite of the test sign is unsupported there. Since $`a`$ fails that test, this contradicts support of the target bit. Consequently there is a transversal $`F`$. Restrict $`Z`$ by requiring agreement with $`a`$ on $`F`$. This keeps $`a`$ and strictly reduces the VC dimension on $`B`$. A surviving shattered $`r`$-subset would give a witness pattern on $`Y`$ whose disagreement set misses $`F`$.

A test or candidate at a node uses at most $`L+1`$ fresh observations. Each restriction adds at most $`L`$ constraints, each from a direct observation or a listed test. The decoder enumerates the countable choices of construction, indices, signs and roles of the inputs. At rank zero any member of the current class suffices, selected by analytic uniformization on the finite constraint list. Invalid branches may return a fixed proper name. After at most $`d`$ strict drops some branch succeeds, with at most

```math
 k=(dL+1)(L+1)=O(d^5 4^d)
```

observed features. Duplicated positions can be read once and reused. Countable enumeration, finite permutations and compositions of the universally measurable maps therefore give exactly the claimed lists. The [selection theorem](CELLS.md#a-more-general-statement-with-observed-features) now yields the empirical and information bounds for the same proper learner.

See the [supplement audit](BOREL-AUDIT.md) for the exact dependence on earlier work and a check of the quantifiers.
