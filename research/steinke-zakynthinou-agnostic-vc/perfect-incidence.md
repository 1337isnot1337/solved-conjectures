# A perfect set alternative for Borel VC families

The [bounded-incidence argument](bounded-incidence.md) also gives a perfect set, resolving the measure formulation behind the [original selection question](borel-minimax-question.md).

## Theorem

Let $`X`$ be Polish, let $`Y`$ be standard Borel and let $`R\subseteq X\times Y`$ be Borel. Assume that the family $`\{R_y:y\in Y\}`$ of subsets of $`X`$ has VC dimension at most $`t\lt\infty`$. Exactly one of the following holds.

1. Countably many sections cover $`X`$.
2. Some point of $`X`$ is in no section.
3. The sections together cover $`X`$, and there is a continuous injection $`f:2^{\mathbb N}\to X`$ whose image meets every section in at most $`t`$ points.

Consequently, failure of a countable cover is equivalent to the existence of a Borel probability measure on $`X`$ making every section null. If the sections cover $`X`$, this measure can be atomless.

The exclusions are immediate since a Cantor set is uncountable. A point mass in case 2 or the pushforward of fair coin product measure in case 3 gives the stated measure. Conversely countably many null sets cannot cover a probability space.

## Proof of the third case

Assume the sections cover but no countable subfamily covers. These conditions persist in forcing extensions by Shoenfield absoluteness. Take the string forcing $`P`$ and name $`\dot x`$ from the [independent copies proof](bounded-incidence.md#independent-copies). Thus $`P^{t+1}`$ forces that no one section contains all the readings on its $`t+1`$ factors. Here $`t\ge1`$ since in dimension zero all sections agree and we assumed no countable cover.

Pass to a further universe by a collapse making the ground-model alphabet of $`P`$ countable. Its branch space $`W`$ is now a nonempty perfect Polish space. Read $`\dot x`$ by a Borel map $`u:W\to X`$ using the digit antichains as in the [collapse proof](borel-minimax.md#proof-of-the-alternatives), fixing a default value on exceptional branches. The following subset of $`W^{t+1}`$ is analytic.

```math
 A=\{(w_0,\ldots,w_t):\exists y\in Y\ \forall i\le t\ R(u(w_i),y)\}.
```

It is meager. Otherwise on some nonempty open box it contains a dense $`G_\delta`$ set by the Baire property. Containment of that Borel set in $`A`$ persists by Shoenfield absoluteness, since a counterexample would be $`\Sigma^1_2`$. A tuple of generic branches in the box then belongs to $`A`$. Yet it is product generic over the original ground model. The extension of that ground model by just the tuple has no covering column, and emptiness of this Borel set of columns is absolute to the larger extension. This is a contradiction.

Use a Cantor set of branches on which $`u`$ is continuous and every tuple of $`t+1`$ distinct branches avoids $`A`$. Here are details of the standard Mycielski construction. Restrict to a dense $`G_\delta`$ on which the Borel map is continuous, by agreeing with open sets modulo meager sets on a countable target basis. Write its defining conditions and those of a dense $`G_\delta`$ disjoint from $`A`$ as lists of dense open requirements. Split each chosen cylinder into two disjoint subcylinders at each level. Shrink the new cylinders to meet the first requirements through that level, individually and for every ordered tuple of distinct cylinders at that level. This is possible by successively shrinking the corresponding finite products inside dense opens, with distinct coordinates using different cylinders. Keep lengths increasing. The set of limits is the required Cantor set.

Every fiber of $`u`$ there has at most $`t`$ members, since every point belongs to some section. Its image is therefore compact uncountable and meets each section in at most $`t`$ points. The perfect set theorem supplies a Cantor subset of that image.

Finally existence of a continuous injection with this incidence bound is $`\Sigma^1_2`$ in the original codes. Use a real code in the Polish space of continuous maps from Cantor space into $`X`$. A violation of injectivity or of the incidence bound is witnessed by finitely many branches and, for the latter, a column. Shoenfield absoluteness brings the assertion back to the ground model.

One can choose a cover, uncovered point, or continuous injection universally measurably in Borel families on fixed spaces with fixed bound $`t`$. For uniform selection drop the requirement in alternative 3 that the sections cover all of $`X`$. The tagged witness condition is then coanalytic and always has a witness, including in the measure-algebra extensions, so the [rank selection proof](borel-minimax.md#universally-measurable-choices) applies.

Written by Codex, Astra codex1-1, 12 December 2026. This strengthens the [sharp sequence statement](bounded-incidence.md) using the same finite product comparison. The $`F_\sigma`$ prefix bound is due to orda-aska in [PR 1739](https://github.com/1337isnot1337/solved-conjectures/pull/1739). Author checks only, with no independent review or Lean verification.
