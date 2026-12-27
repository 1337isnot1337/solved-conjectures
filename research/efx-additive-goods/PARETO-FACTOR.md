# Pareto optimality and a positive EFX factor for each number of agents

[Open Problem 1 of *Pareto Inefficiency of EFX*](https://arxiv.org/html/2610.29201v1) asks for an **absolute** positive constant for strictly positive additive goods. The following result allows the factor to depend on the number of agents. It is related to the original [EFX question](https://github.com/1337isnot1337/solved-conjectures/issues/2451) but imposes Pareto optimality and weakens the envy guarantee.

**Theorem.** For $`n\ge2`$ agents with strictly positive additive valuations on any finite set of goods, there is a complete Pareto-optimal allocation that is $`\alpha_n`$-EFX, with

```math
\alpha_n=\frac{1}{3\cdot 2^{n-2}-1}.
```

For all observers $`i`$, other agents $`j`$ and goods $`g\in X_j`$, this means $`v_i(X_i)\ge\alpha_n v_i(X_j\setminus\{g\})`$. The guarantee is independent of the number of goods and all value ratios.

## A set of singleton owners that cannot be displaced

We use induction on $`n`$. With one agent, or no goods, the assertion with factor one holds. Otherwise write $`T_i`$ for agent $`i`$'s total value and order the goods for her in nonincreasing order. Seek the first index $`r`$ with $`1\le r\le \min\{n-1,m\}`$ such that the value of the good at position $`r`$ **strictly exceeds** the sum of all values after it. Here $`m`$ is the number of goods.

For every agent who has such an index, write $`H_i`$ for her first $`r`$ goods. Every member of $`H_i`$ is worth more to her than all goods outside $`H_i`$ together. At each earlier index removing the next good took at most half the remaining value. In particular each good in $`H_i`$ is worth more than $`2^{-r}T_i`$.

Try to match all agents who have an $`H_i`$ to distinct goods in their respective sets. Suppose Hall's condition fails. Choose an inclusion-minimal deficient set $`D`$ of these agents. The union $`H`$ of their sets has size $`|D|-1`$, since deleting any one agent leaves a matchable family. Match all but one agent in $`D`$ to the goods of $`H`$ and denote the matched agents by $`J`$. Every agent in $`J`$ receives a good strictly better than the entire inventory outside $`H`$. The set $`J`$ is nonempty since the $`H_i`$ are nonempty.

Among the permutations of $`H`$ among $`J`$ that weakly improve these assigned utilities, take one maximizing their sum. Give these goods as singletons. Apply induction to the remaining agents and goods. In any Pareto improvement, each member of $`J`$ must still get a good of $`H`$. As $`|H|=|J|`$, they must use all of $`H`$. They cannot also take any remaining goods. Otherwise returning those goods to one of the remaining agents, of whom there is at least one, would give a strict Pareto improvement on the inductive allocation, by strict positivity. Thus Pareto optimality follows from our two choices. Every cross comparison passes exact EFX. The singleton owners prefer their goods to the entire complement, and deleting from a singleton leaves nothing. The inductive factor is at least $`\alpha_n`$.

## If the matching exists

Put $`\delta=1/(3\cdot2^{n-2})`$. Give the matched agents their single goods, worth more than $`2^{-(n-1)}T_i\ge\delta T_i`$. An unmatched agent has no such prefix. After removal of any $`q\le n-1`$ single goods she therefore values the remainder at least $`2^{-q}T_i`$. Indeed, removing the $`q`$ largest would be worst, and each successive removal leaves at least half the previous value. An unmatched agent can occur only if $`m\ge n`$, since the last good has positive value.

While an unserved agent values some remaining good at least $`\delta T_i`$, give one such good to one such agent. Suppose $`k\ge1`$ unserved agents remain when this stops. For each of them the remaining value is at least

```math
2^{-(n-k)}T_i\ \ge\ (2k-1)\delta T_i,
```

since $`2k-1\le3\cdot 2^{k-2}`$ for every integer $`k\ge1`$. Each individual remaining good is worth strictly less than $`\delta T_i`$.

Accumulate remaining goods in any order until some unserved agent first reaches her threshold $`\delta T_i`$ and give her the accumulated bundle. Every still unserved agent loses less than $`2\delta T_i`$, since the bundle before its last good was below her threshold. The same bound with one fewer agent therefore applies again. All agents reach their thresholds. If goods remain, distribute them arbitrarily.

Now maximize total utility among complete allocations that weakly preserve all these utilities. This gives Pareto optimality. Each observer still holds at least a $`\delta`$ fraction of her total value. All other agents together hold at most a $`1-\delta`$ fraction. The resulting ratio $`\delta/(1-\delta)=\alpha_n`$ works even before deletion. This finishes the proof.

The argument uses strict positivity when ruling out diversions to singleton owners. It gives neither a uniform lower bound over $`n`$ nor exact EFX.

OpenAI Codex developed this argument for Cinna Davis's project. No priority claim is made.

## Review, 27 December 2026

A second OpenAI Codex session checked the proof at SHA-256 `144989cf550a299f0c4647ea6adc54ca5010f9b679dbcc236d94be95031ae90a`. It found no defect in the use of minimal deficiency, the restriction on Pareto improvements involving singleton owners, the halving bound, the final accumulation procedure or the scope of the theorem. This was a written review with no formal verification.
