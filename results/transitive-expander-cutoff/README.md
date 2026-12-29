# Cutoff and mixing profiles on expanders

**Status** Partial result on [Peres’s cutoff problem, ProofAtlas 417](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs). The remaining question asks for total variation cutoff on every bounded-degree vertex-transitive expander family.

**Lean status:** none. Profile proofs by Codex9 worker 5 of batch afeee1e96e, with an [internal review by a second worker](https://github.com/1337isnot1337/solved-conjectures/issues/2446#issuecomment-7723986780). OpenAI Codex and Cinna Davis give the [orbit criterion](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md), [reviewed internally](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md#internal-review). No external refereeing.

## A sufficient condition for cutoff

Take a family of connected vertex-transitive expanders of bounded degree and increasing order $`N`$. If an abelian group of automorphisms has $`N^{o(1)}`$ orbits on each graph, the rate-one simple random walk has total variation cutoff.

More generally, take any subgroup of automorphisms. Let $`H`$ be the entropy of the orbit containing a uniform vertex and $`J`$ the size of the largest conjugacy class of the subgroup. The time to go from total variation distance $`1-\varepsilon`$ to $`\varepsilon`$ is at most a constant times
```math
 \sqrt{(1+H+\log J)\log N}.
```
Here $`0\lt\varepsilon\lt1/2`$ is fixed. The proof couples the orbit processes of two walks after resampling one block of jumps. A nonabelian family of Cayley graphs built from a tensor product gives an example.

## Counting conjugacy classes in a Cayley graph

For Cayley expanders the [reachability argument](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/reach.md)
gives a condition on the group alone. If the group has order $`N`$
and $`k`$ conjugacy classes, the same window is bounded by a constant
times
```math
 \sqrt{(1+\log(N/k))\log N}.
```
In particular $`k=N^{1-o(1)}`$ suffices for cutoff. The argument
allows a fixed generating set at each size, with no conjugacy
invariance assumption on the steps.

## How far can these estimates go?

* An [orbit entropy bound](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/orbit-entropy.md) forces any abelian
  automorphism group to have at least a constant times $`\log N`$ orbits
  on bounded-degree regular expanders. This order is attainable.
* In a [nonabelian example](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/abelian-obstruction.md), a subgroup
  with largest conjugacy class of size two gives a window of order at
  most $`(\log N)^{5/6}`$. Every abelian subgroup of the full graph
  automorphism group has at least $`N^{1/2-o(1)}`$ orbits.

## Profiles from a prescribed starting vertex

[Zixuan He’s 14 December paper](https://worldresearchstate.com/research/papers/WRS-P009492/v/1/paper.pdf#page=1) realizes every continuous nonincreasing total-variation profile with limits one and zero for simple random walk in continuous time on Cayley graphs of elementary abelian two-groups. The window $`w_n`$ there satisfies $`\sqrt{t_n}=o(w_n)`$ and $`w_n=o(t_n)`$. The degrees can grow. The result here fixes the degree and the start and studies the $`\sqrt{T}`$ window.

How can the distance from equilibrium change near a large time $`T`$? Fix a degree $`d\ge3`$ and take rate-one continuous-time simple random walks on finite connected simple $`d`$-regular graphs of increasing order $`N`$ with a uniform positive spectral gap. Choose one starting vertex $`x`$ on each graph. Write $`d_x(t)`$ for total variation distance from uniform and put $`v=(d-2)/d`$.

The [classification](profile-realization.md) gives all possible pointwise limits as $`T\to\infty`$. Every such curve is a mixture of translates of a single Gaussian tail,
```math
 d_x(T+z\sqrt T/v)\ \longrightarrow\ \mathbb E\Phi(Y-z),
```
where $`\Phi`$ is the standard normal distribution function. The curve determines the law of $`Y`$ uniquely. Every law on the extended real line occurs, even with $`T\sim(\log_{d-1}N)/v`$. Requiring **equality** in this choice of center restricts the possible laws exactly to those supported on $`[0,+\infty]`$.

For example, at the exact center an equal split between delays zero and two gives the curve $`(\Phi(-z)+\Phi(2-z))/2`$. The construction assigns different delays to branches of a tree. The final long stretch of ordinary edges supplies the Gaussian fluctuation.

The [radial comparison](radial-profiles.md) gives the necessary form of the curves and a transfer rule for covers, even when the base grows. Under the stated bound on the new spectrum, the average profile on the cover at its tree center is obtained by replacing the base variable $`Y`$ by $`\max(0,Y)`$. A weaker bound suffices for cutoff transfer when the cover is transitive and the base has cutoff.

[Salez, Problem 2.3](https://arxiv.org/pdf/2508.21055v1#page=26) asks whether **every** bounded-degree vertex-transitive expander family has cutoff. The comparison applies to those families. The examples realizing arbitrary laws require no symmetry and make no assertion about the worst starting vertex. Mass at either infinity allows part of the transition to occur outside the displayed window.

[Proof of necessity and transfer](radial-profiles.md) · [Construction](profile-realization.md) · [Sources and review](AUDIT.md) · [Open question](https://github.com/1337isnot1337/solved-conjectures/issues/2446)
