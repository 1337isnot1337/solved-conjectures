# Linear information from a choice depending only on the trace cell

**A positive case of [Steinke and Zakynthinou, Conjecture 6](https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf#page=4).** Let $`H`$ be a nonempty Polish space of names and $`X`$ a standard Borel feature space. Assume binary evaluation $`e:H\times X\to\{0,1\}`$ is Borel and has VC dimension $`d\ge1`$. A trace cell is the following subset of names, for any finite tuple of features and prescribed predictions.

```math
 C(x,v)=\{h\in H:e(h,x_j)=v_j\text{ for all }j\}.
```

**Theorem.** Suppose every nonempty trace cell is nonmeager in its own closure. Then for each $`n\ge d`$ one distribution-independent proper randomized learner has expected empirical excess $`O(\sqrt{d/n})`$ on every labeled sample and conditional mutual information $`O(d)`$ for the actual returned name under every iid law. The constants are absolute. The learner is universally measurable, with completed joint laws, and the information bound holds on each fixed paired pool as well.

In particular this holds if each function $`h\mapsto e(h,x)`$ is Baire class one. In that case both prediction fibers are $`G_\delta`$, so every nonempty cell is a dense $`G_\delta`$ in its closure. For these classes this removes the exponential dimension dependence of the [countable reconstruction argument](RECONSTRUCTION.md) for learning. It does not give a linear sample compression scheme.

## Why the set of names suffices

A deletion that leaves only one possible extension of a trace preserves its entire cell as a set of names. This is the only case in which we need the chosen name to stay fixed. When both extensions are possible the existing information argument pays for the **whole mass** of that fiber, up to an absolute factor. We can therefore choose a representative using all the observations, provided equal cells always give equal names.

For each nonempty closed $`K\subseteq H`$, choose a countable list in $`K`$ meeting every trace cell that is nonmeager relative to $`K`$. This can be done universally measurably in $`K`$ with its Effros Borel structure. Here are details of the variable-space step in the [category lemma](MINIMAX.md#two-ingredients).

Use a fixed compatible complete metric on $`H`$ and a countable basis of open balls with rational radii and centers from a fixed dense set. Parametrize $`K`$ by an open continuous surjection $`g_K:\mathbb N^{\mathbb N}\to K`$, Borel in the pair of inputs. At the first level enumerate the basic balls meeting $`K`$ with diameter bound $`2^{-1}`$, using twice the radius as an upper bound. At subsequent levels enumerate those meeting $`K`$ with bound $`2^{-j}`$ at level $`j`$ and with the center distance plus the child radius strictly less than the parent radius. Repetitions are allowed. Each branch has a unique limit in $`K`$. The image of each nonempty-prefix cylinder is exactly the intersection of $`K`$ with its final ball. Every point of that intersection can be followed down the tree, and nested closed balls after one more step keep every limit inside the open ball. This proves the assertions, including when $`K`$ has isolated points.

Apply the category lemma to $`(w,x)\mapsto e(g_K(w),x)`$ on Baire space, with parameter $`K`$. The dimension bound is unchanged. To choose the lists uniformly, consider the requirement that a list meet all nonmeager finite trace cells. For any fixed trace length the family of cells has finite VC dimension. Indeed on $`s`$ points its growth is bounded by the signed dual growth function raised to that length, still polynomial. Apply the category lemma to each length and concatenate. The requirement on the list is coanalytic since failure has a finite feature tuple and labels as witnesses and nonmeagerness of a Borel section is Borel in the parameters. Existence holds in all forcing extensions by the same argument. The [rank selection argument](MINIMAX.md#universally-measurable-choices) therefore provides one universally measurable list rule. A nonmeager Borel trace in $`K`$ is comeager in some nonempty relative open set. Its inverse image is comeager in the nonempty open preimage since a continuous open surjection pulls nowhere dense sets back to nowhere dense sets. Push the resulting list forward by $`g_K`$. The list can now be fixed for each closed set once and for all.

Given the finite presentation of a feasible cell $`C`$, compute $`K=\overline C`$. The map to closed sets is universally measurable. Hitting an open set is equivalent to the existence of a name in $`C`$ in that open set, an analytic condition by joint Borel evaluation. Take the first entry of the list for $`K`$ that belongs to $`C`$. Countable testing is universally measurable and succeeds by hypothesis. Two presentations of the same cell give literally the same closed set, list and first successful index. The construction never asks for a measurable well-order.

## A more general statement with observed features

Allow a countable collection of Borel maps

```math
 (u,w)\longmapsto f(u,w)\in H,\qquad u\in X^j,\quad w\in W,\quad 0\le j\le k,
```

where $`W`$ is a Polish space for the chosen map. Suppose for every nonempty cell on a tuple there is a map and a subtuple $`u`$ of its features for which the inverse image $`\{w:f(u,w)\in C\}`$ is nonempty and nonmeager in its closure. Then the same empirical bound holds with whole-name information $`O(d+k)`$. The theorem is the identity map with no observed features. Ordinary countable [local reconstruction](RECONSTRUCTION.md) is the case of singleton $`W`$.

Indeed apply the previous closed-set construction on $`W`$ with $`u`$ as an additional parameter, using the pulled-back evaluation. For each map and subtuple take the resulting countable list of candidates in $`H`$. If a closure is empty skip that list. A nonmeager inverse image guarantees success, but we never have to decide nonmeagerness. Order witnesses by a fixed enumeration of the pairs (map, list index), then lexicographically by increasing tuples of observed positions. Include finite permutations as map choices. Take the first successful witness. For a **fixed cell**, deleting a position and renumbering removes just the witnesses using that position and preserves the relative order and values of all other witnesses. This is because the closure used by a surviving list is computed from the same set $`C`$ and the same parameter $`u`$.

## Checking the information comparison

Use the repository's [multiscale entropy objective and empirical estimate](PROOF.md#1-the-learner-and-its-empirical-error) on the finite traces. Return the name chosen above for the drawn trace. Feasibility of each trace is analytic, and on a fixed finite trace set the unique optimizer is continuous in the loss weights by compactness and uniqueness. The finite random draw with an independent uniform seed and the final name are universally measurable. Compositions here are between standard Borel spaces, so one can take Borel versions successively under each input law.

For clarity we check the only change to [the deletion argument](PROOF.md#3-removing-one-example). Work on any ordered block with $`n>d`$ positions. Write $`q`$ for the optimized full trace law and $`r'_i`$ for the law on full traces after zeroing loss weight $`i`$ and removing position $`i`$ from all the restriction entropies. The earlier trace estimates, with squared Hellinger distance defined as the squared Euclidean distance of square roots, give

```math
 \mathbb E\sum_i H_2^2(q,r'_i)=O(d),
 \qquad
 \sum_i\mu_i\le 4d+4\sum_i H_2^2(q,r'_i),
```

where $`\mu_i`$ is the mass under $`r'_i`$ of full traces in two-element deletion fibers. The expectation is over the common random weights. These estimates concern only the binary traces. In particular the second one follows by charging the lighter endpoint under $`q`$ on each unit-distance edge, using equal splitting under $`r'_i`$ and the weighted unit-distance bound.

Let $`E_i`$ consist of traces whose chosen witness reads position $`i`$. Thus $`\sum_i q(E_i)\le k`$ and

```math
 \sum_i r'_i(E_i)\le 2k+2\sum_i H_2^2(q,r'_i).
```

Couple a draw from $`r'_i`$ with its shortened trace by projection. Lift the first by the full name rule and the second by the short name rule. Outside the two-element fibers and $`E_i`$ the names are identical by the set equality and witness order above. The squared Hellinger distance is at most twice the probability of unequal names, hence at most $`2(\mu_i+r'_i(E_i))`$. This permits both names of a split fiber to differ from the new one.

The projected trace law minimizes the shortened objective with bonus $`\tau\log 2`$ per unit mass on split fibers, by equal splitting. The unchanged entropy comparison bounds its squared Hellinger distance to the shortened optimizer by $`(\log 2)\mu_i`$. The same short lift applies to both. The triangle inequality and the preceding sums therefore bound the expected sum of squared deletion distances on actual names by $`O(d+k)`$. The [selector calculation](PROOF.md#4-information-in-the-returned-hypothesis) transfers this to every fixed pairing. For $`n=d`$ use selector entropy directly. For an iid pairing the universally measurable maps have Borel versions under the joint experiment, so the conditional finite channels agree almost everywhere and their information integrates. This is information in the whole output, including any distinctions between names of the same predictor.

## Limits

The linear bound in the general jointly Borel case in [issue 240](https://github.com/1337isnot1337/solved-conjectures/issues/240) remains open here. For example, on Cantor space with names and features both infinite binary strings, predict one for equality modulo finitely many bits. Each positive cell for one feature is a countable dense meager set, so closure alone loses its identity. One observed feature suffices in that example by enumerating its finite changes, with a fixed list from infinitely many classes for the all-negative trace.

For the arbitrary jointly Borel class, apply the observed-feature statement with $`W`$ a singleton to the [countable reconstruction maps](RECONSTRUCTION.md). These maps need only be universally measurable. In this singleton case each witness consists of a map and a subtuple. Test its value for membership directly and skip the closure operation. The same witness order and proof give $`O(d^5 4^d)`$ whole-name information. See the [supplement audit](BOREL-AUDIT.md) for scope and attribution.
