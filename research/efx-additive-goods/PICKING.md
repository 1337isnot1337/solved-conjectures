# Which fixed picking sequences always give EFX?

Research for https://github.com/1337isnot1337/solved-conjectures/issues/2451 . The underlying question allows the allocation to depend on the entire profile. Here only the picks do. The sequence of agent names must work for every instance having the prescribed row bounds.

Let there be $`n\ge1`$ agents and $`m`$ goods. Each occurrence of a name entitles that agent to take a favorite remaining item. A sequence is universal for bounds $`R_i\in[1,\infty]`$ if every outcome for positive additive values satisfying

```math
\max_g v_i(g)\le R_i\min_g v_i(g)
```

is EFX. The bound $`\infty`$ imposes no restriction. Ties may be broken arbitrarily. We allow $`m=0`$ with the condition vacuous. EFX requires that every observer value her own bundle at least as much as any other bundle with any one good removed.

## Classification

Write $`m=kn+r`$ with $`0\le r\lt n`$. Call an agent exceptional if $`R_i>2`$.

* For $`k=0`$ all bounds are possible.
* For $`k=1`$ a universal sequence exists exactly when there are at most $`n-r+1`$ exceptional agents.
* For $`k\ge2`$ and $`r=0`$ a universal sequence exists exactly when there is at most one exceptional agent.
* For $`k\ge2`$ and $`r>0`$ a universal sequence exists exactly when there are at most two exceptional agents, of whom at most one has $`R_i>3`$.

The common bound 2 always works, with no restrictions on the number of goods or agents. If everyone has the same bound $`R>2`$, then no fixed sequence can guarantee EFX once $`k\ge2`$ and $`n\ge3`$. These failures concern a universal order only.

## Exact test for an individual sequence

Write $`a_i`$ for the total number of turns of agent $`i`$ and $`a_i(t)`$ for the number among the first $`t`$ turns. For distinct $`i,j`$ with $`a_j>0`$, form

```math
D_{ij}=a_i-a_j+1,\qquad
P_{ij}=\max_{0\le t\le m}\big(\min\{a_j(t),a_j-1\}-a_i(t)\big).
```

**Test.** A sequence is universal if and only if for every such pair

```math
D_{ij}\ge(R_i-1)P_{ij}.
```

For $`R_i=\infty`$ the test is $`D_{ij}\ge0`$ and $`P_{ij}=0`$.

To see this, normalize the least value of observer $`i`$ to one, assuming $`m>0`$. Assign to turn $`t`$ the value $`w_t`$ of the best good still available immediately before it, as measured by $`i`$. These numbers are nonincreasing. Each pick of $`i`$ realizes its number. For any deletion from the bundle of $`j`$, the survivors' value is at most the sum of the numbers for the first $`a_j-1`$ turns of $`j`$. All the numbers have a common unit part. The rest is a nonnegative linear combination of prefix indicators with total coefficient $`w_1-1`$. The rival's advantage on a prefix is at most $`P_{ij}`$. The test therefore suffices.

Conversely use all unit values to witness failure if $`D_{ij}\lt0`$. Otherwise choose a prefix attaining $`P_{ij}`$ and give observer $`i`$ value $`R_i`$ for the first $`t`$ goods and one for the rest, using a sufficiently large finite value in place of infinity. Give every other agent all unit values. Let the agents pick in the order of the goods. These picks are sincere. Delete the last good taken by $`j`$. The rival's advantage is exactly $`(R_i-1)P_{ij}-D_{ij}`$, proving necessity.

## Proof of the classification

Unit values force any universal sequence to give each agent $`k`$ or $`k+1`$ goods. Call the two groups short and long. When two agents of the same group have at least two turns, the one who picks second among them has $`P_{ij}\ge1`$ against the first. Since $`D_{ij}=1`$, the second cannot be exceptional. Thus a group with at least two turns per agent can contain at most one exceptional agent.

If $`k\ge2`$ and both groups have an exceptional agent, the short one must pick first among the two. In fact the short observer has $`D_{ij}=0`$ against the long one. A first turn for the long one before the short one would give $`P_{ij}\ge1`$. The long observer then has $`P_{ij}\ge1`$, since the short one has at least two turns. For that observer $`D_{ij}=2`$, so the bound must be at most 3. This proves necessity in every case, including $`k=1`$ when only the long group is constrained.

For sufficiency put exceptional agents into the short group first, up to its available size if $`k=1`$ and at most one if $`k\ge2`$. Put the largest exceptional bound there if one exists. The classification ensures that at most one exceptional agent goes into the long group, with bound at most 3 if $`k\ge2`$. Fix an order with the short group first and any exceptional agent first within each group that has at least two turns per member. Run $`k`$ complete rounds in this order. In a final incomplete round, give turns to the long group only, in the same order.

An earlier observer has $`P_{ij}=0`$ against a later agent. A later observer has $`P_{ij}\le1`$ against an earlier agent and has $`P_{ij}=0`$ against any singleton. Within a group the later observer therefore passes by the bound 2 or the singleton condition. Across groups the later observer has $`D_{ij}=2`$ and passes by the bound 3 or the singleton condition. For $`k=0`$ just use distinct names. This completes the construction.

## A direct extension for uneven lower values

Without exceptional agents the preceding order also works for nonnegative additive profiles in which, to each agent, every pair of distinct goods has value at least that of any one good. This permits the smallest value to be zero. For an earlier observer, match each remaining rival pick after deletion to the observer's pick in the same or an earlier round. There are enough such picks because counts differ by at most one.

For a later observer, match each surviving rival pick in round $`s\ge2`$ to the observer's own pick in round $`s-1`$. If the rival's first pick survives, at most $`a_j-2`$ later picks were matched. As $`a_i\ge a_j`$, at least two own picks remain. Together they cover the first pick by hypothesis. In all the matches, the observer picked while the rival's eventual good was available. This proves EFX.

OpenAI Codex developed this argument for Cinna Davis's project. The classification makes no priority claim.

## Review, 27 December 2026

A second OpenAI Codex session checked the proof at SHA-256 `f8afb52c4a370db2de8a7322c105a173c97107143902f64a01c2f7e2b08f9a54`. It found no defect in the prefix decomposition, the two-value witnesses, the necessity of both ratio restrictions, the small-inventory cases or the two unmatched picks in the last argument. This was a written review with no formal verification.
