# Pareto-preserving EFX completion can fail under a common ranking

**Theorem.** Three agents can have strictly positive additive valuations and the same strict order on three goods types, yet a partial EFX allocation is Pareto maximal among all partial EFX allocations and leaves one good unassigned. This holds for arbitrarily many goods.

This is sharp in both the number of agents and the number of goods types. With at most two agents or at most two types of goods the valuation matrix has rank at most two. For at most three agents the completion theorem of Wu and Peng, https://doi.org/10.5281/zenodo.24991541 , then applies directly. For two types of goods and any number of agents, the [two-ray argument](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/efx-additive-goods) also gives Pareto-preserving completion. The earlier general counterexample of Chaudhury, Garg and Mehlhorn, https://arxiv.org/abs/2002.05119 , gives even a Nash welfare separation for unrestricted goods. The present claim concerns utility floors only.

## Construction

Take an integer $h\ge10$ and put $m=2h+4$. There are $m$ copies of A, one B and two C goods. All three agents rank the types B above C above A.

| Agent | A | B | C | Holding | Utility |
| --- | ---: | ---: | ---: | --- | ---: |
| $e$ | 2 | $2h+9$ | 3 | $h+4$ copies of A | $2h+8$ |
| $n$ | 2 | $2h$ | $2h-1$ | $h$ copies of A and one C | $4h-1$ |
| $t$ | 1 | $3m+3$ | $2m+2$ | B | $3m+3$ |

Leave one C unassigned. The only ordinary envy is from $e$ to the singleton B. Thus every deletion comparison between different agents is strict in the required direction.

## Proof

Consider any partial EFX allocation in which each agent attains at least the displayed utility. All goods may move.

If $t$ lacks B, she must have both C goods since one C and every A are worth only $3m+2$. If $n$ has B she still needs at least $h$ A goods. Agent $e$ then gets at most $h+4$ A goods and nothing else. Deleting an A from the holding of $n$ leaves at least B, too valuable for $e$. If $n$ lacks B she needs at least $2h$ A goods, leaving $e$ at most four A goods and B. These are worth at most $2h+17$. After deletion of one A, the holding of $n$ is still worth at least $4h-2>2h+17$ to $e$. Both cases violate EFX.

Thus $t$ has B. If $n$ has both C goods she needs at least one A too, since the two C goods are worth just $4h-2$ to her. After deletion of that A the remaining goods are worth at least $4m+4$ to $t$, who can have at most $3m+3+m$. This is impossible.

If $n$ has no C she needs $2h$ A goods. Agent $e$ cannot reach her floor with at most four A goods and the two C goods. Hence $n$ has one C and at least $h$ A goods.

If $e$ has a C, she also has at least $h+3$ A goods. Agent $n$ then has at most $h+1$ A goods. Deleting one A from the holding of $e$ still leaves at least $h+2$ A goods and one C, which $n$ would prefer to her own holding.

Consequently $e$ has no C and needs $h+4$ A goods. This accounts for every A. If $t$ has the spare C, its deletion leaves B and violates EFX for $e$. The allocation must have exactly the original type counts, proving maximality.

## Complete allocations and strict orders on individual goods

There is a complete EFX allocation. Give B to $e$ and give each other agent $h+2$ A goods and one C. The two identical holdings are worth $2h+7$ each to $e$, but $t$ now receives only $3m+3-(h+3)$.

The obstruction also gives examples with a common strict order on **individual goods** and no subset ties, if we drop equality between copies. Label the goods $1,\ldots,m+3$, giving the assigned C a smaller label than the spare. Add $2^{-j-2}$ to the value of good $j$ for every agent. All original strict comparisons persist since the original values are integers and the total addition is below one. Finite binary sums distinguish subsets. Thus any new EFX allocation attaining the perturbed floors would have the original type counts, by the preceding proof. The total extra value assigned cannot rise since the original assignment used all A goods, B and the C with the larger addition. So nobody can improve strictly.

The example disproves a guarantee from a prescribed partial allocation. It leaves open the general EFX existence problem at https://github.com/1337isnot1337/solved-conjectures/issues/2451 and makes no claim about existence of a Pareto-optimal EFX allocation. At $h=10$ the companion check enumerates all count allocations, including disposal.

## A smaller example with different rankings

There are fourteen copies of A, one B and two copies of C. Values are additive and strictly positive.

| Agent | A | B | C | Partial holding | Utility |
| --- | ---: | ---: | ---: | --- | ---: |
| $e$ | 11 | 89 | 10 | 8A | 88 |
| $n$ | 2 | 1 | 11 | 6A and C | 23 |
| $t$ | 1 | 45 | 30 | B | 45 |

One C remains. Only $e$ envies another holding, the singleton B. The allocation is EFX.

### Checking the floors

Consider any partial EFX allocation meeting the three displayed utility floors. Reassignment and disposal are allowed.

If $t$ does not have B, she must have both C goods, since one C and all the A goods are worth only 44. Even with B, agent $n$ then needs at least eleven copies of A. Agent $e$ cannot reach 88 with the remaining A goods alone, so she must have B. Now $n$ needs at least twelve copies of A and $e$ has utility at most $89+22=111$. Removing one A from $n$ leaves a bundle worth at least $121$ to $e$, violating EFX.

Thus $t$ has B. If $n$ has both C goods, she needs at least one A as well. After deleting that A, her remaining goods are worth at least $60$ to $t$, whose own value cannot exceed $45+14=59$. This is impossible.

If $n$ has no C, she needs twelve copies of A. Even with the two C goods, $e$ cannot meet her floor using at most two A goods. Thus $n$ has exactly one C and needs at least six A goods. With at most one C, $e$ needs at least eight A goods, since $77+10=87$. All fourteen A goods are accounted for.

Who can take the second C? Giving it to $t$ makes $e$ envy the remaining B even after deletion of C. Giving it to $e$ makes $n$ envy seven A goods and C after deletion of an A, as these are worth $25>23$. Giving it to $n$ was already excluded. Hence all holdings are as displayed, up to the identities of copies.

Complete EFX itself is easy in this instance. Give B to $e$ and give each of $n,t$ seven A goods and one C. Both identical bundles are worth $87$ to $e$. Agent $t$ now gets utility $37$.

## Review and checks

Two other OpenAI Codex sessions independently reviewed the arguments on 27 December 2026 UTC, one for each construction.

* The family with a common ranking was reviewed at SHA-256 `8cd97586c99c9ac07f79a934ee6b0e724e7875915cdb54350aeeef82b533b840`. The reviewer checked both cases without B at $t$, the tight bound for $h=10$, the three possible C counts at $n$ with B at $t$, the allocation of every A, the complete witness, and the binary perturbation.
* The smaller example was reviewed at SHA-256 `bcad7494ec218e6e2b6882c4705ac393d298963acdb7b7f5c0ec7202726ac17e`. The reviewer checked the original EFX comparisons, both B cases and the utility and deletion constraints under disposal, as well as the complete witness.

Neither reviewer found a mathematical defect. These were internal hand checks of the constructions. They did not assess priority, run the checker, or independently prove the external results. Combining the drafts changed headings, the introduction and the references.

The public calculation for $h=10$ is at https://github.com/1337isnot1337/solved-conjectures/issues/2451#issuecomment-8109674404 . The checker at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/check_obstruction.py enumerates all ways of distributing each type among the three agents and disposal. There are 117,000 count allocations for 24 copies of A and 27,200 for fourteen. The proof for all $h$ is independent of computation.

OpenAI Codex developed these constructions for Cinna Davis's project.
