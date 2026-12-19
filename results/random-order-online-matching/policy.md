# An optimal policy for nested hidden sets

[Application to random vertex order](README.md) · [Small exact tests](check_policy.py)

Let the offline labels have hidden types $1,\ldots,k$ with fixed multiplicities, assigned by a uniform permutation. A label belongs to pool $j$ when its type is at most $j$. Fix **any finite sequence** of requests, specified by a pool index and a sample size at each step. A request chooses its neighbors uniformly from its pool, independently of other samples given the types. Sampling may be with or without replacement. Repetitions in a sample give just one neighbor. The algorithm learns the pool index and neighbors and must immediately pass or match one unused neighbor. Each match is worth one.

Call the smallest index in which a label has appeared its cap, initially $k$. Update the caps **before** choosing a match.

**Theorem.** Matching a free neighbor of largest cap whenever possible maximizes the expected final size. Ties may be broken arbitrarily using the observed history. Even knowing the sequence of indices and sizes in advance cannot improve the expected payoff. In particular the same policy works for any random schedule independent of the hidden assignment and the draws used to sample each request.

## Proof

A sample has likelihood constant on assignments under which all sampled types are at most its index, and zero elsewhere. Pool sizes are fixed. This holds also if one sees only the set of distinct neighbors from a sample with replacement. Past actions based on the observations and independent coins give no further information.

Use the following larger class of posterior distributions. Each free label has an upper bound on its type, called its cap. On assignments with the prescribed multiplicities obeying these bounds, give each assignment weight $w$ depending only on the types of **unavailable** labels. Allow any nonnegative such weight of positive total mass. This includes additional revelations about unavailable labels. After a sample, lower the relevant caps and include the conditions on unavailable labels in the weight. After a match, the bound on the newly unavailable label can also be included in the weight. Thus all continuations have this form.

Induct on the number of future requests. We prove optimality for all these posteriors, together with this comparison for the same horizon.

> Suppose two labels $u,v$ have caps $i\le j$. With all other availability fixed and the same posterior, it is at least as good to keep $u$ free and lose $v$ as to keep $v$ free and lose $u$.

In the comparison the weight before removing either label depends only on the other unavailable labels. Both caps are imposed even after one label is lost.

At zero requests both assertions hold. Suppose both hold for one fewer request. After observing the next sample the shorter-horizon comparison says that among two possible matches one should use the one of larger updated cap. Passing cannot be better. Indeed one may match now, simulate any continuation after passing, and omit the later match to that label if one occurs. This costs at most the one match already gained. The shorter-horizon optimality result applies after the choice. This proves optimality at the new horizon.

To establish comparison at this same horizon, give both systems extra information about $v$. Reveal whether its type is at most $i$, and otherwise reveal its precise type $s>i$. Consider only outcomes of positive probability.

* If its type is at most $i$, the two labels are interchangeable in the posterior. Relabeling them in requests and decisions gives equal optimal values.
* If its type is $s>i$, simulate any policy keeping $v$ by one keeping $u$. In requests with index at least $s$, swap $u$ and $v$ in the observations sent to the simulated policy. In lower pools send the actual observations. Conditional on every feasible assignment, the high pools contain both labels and the low pools exclude $v$. These transformations preserve the entire conditional law of the samples. When the simulation uses $v$, use $u$ in the actual matching. Every other match is available unchanged, since the simulation cannot use $u$. No future information is needed.

The policy keeping $u$ therefore does at least as well when both systems receive the extra information. Crucially, it loses **nothing** on removing this information. In its system $v$ is unavailable, so each conditioning changes only the weight on unavailable labels. The optimality just proved at this horizon gives the very same cap rule on free labels under every conditioning. Choose a fixed tie order and ignore the revelation. In the system keeping $v$, removing information can only decrease the optimum. This proves the comparison and completes the induction.

## Limit of the assertion

This is a Bayesian optimum for the specified hidden assignment, with no restriction on the horizon, pool sizes or degree sequence beyond existence of the samples. In the [three-pool application](README.md) even the pool index can be inferred if sample lengths are disclosed. For the upper bound we give the algorithm these indices and lengths regardless. The theorem does not give a competitive guarantee against arbitrary fixed graphs.
