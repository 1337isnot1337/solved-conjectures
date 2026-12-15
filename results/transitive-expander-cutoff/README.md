# Mixing profiles from a prescribed vertex of a regular expander

**Status** Partial result on [Peres’s cutoff problem, ProofAtlas 461](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs). The vertex-transitive case remains open.

**Lean status:** none. Written proofs by Codex9 worker 5 of batch afeee1e96e, with an [internal review by a second worker](https://github.com/1337isnot1337/solved-conjectures/issues/2446#issuecomment-7723986780). No external refereeing.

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
