# The sharp large-sample bound for two-point transversals

**Partial result on [Erdős Problem 644](https://www.erdosproblems.com/644).** Let $`f(k,p,2)`$ be the largest possible transversal number of a family of $`k`$-element sets when any subfamily of at most $`p`$ sets can be met by two points. If $`p`$ and $`k/\sqrt p`$ both tend to infinity, then

```math
 f(k,p,2)=(1+o(1))\frac{k}{\sqrt p}.
```

Complete uniform families attain this leading term. The upper bound holds on an arbitrary ground set. The [proof](PROOF.md) also treats the convention testing exactly $`p`$ distinct sets, including what happens for smaller families.

## Why the constant is one

Suppose no $`T`$ points meet every set. Each time we specify at most $`T`$ points, we can select a member of the family missing all of them. We track the pairs that still hit all selected members. A single estimate pays for both the points that occur in many surviving pairs and those that see very few groups of neighbors. An array of columns then covers the pairs in the frequent part. When both $`T`$ and $`k/T`$ grow, just $`(1+o(1))(k/T)^2`$ selections suffice to eliminate every pair. Counting pairs in the complete family shows this cannot be improved to a smaller leading constant.

## A fixed sample of seven

A [separate theorem](fixed-seven/README.md) proves the leading coefficient $`3/4`$ when containment of a member is determined by $`d`$ additive score thresholds on disjoint blocks and $`d^2`$ times the largest block size is $`o(k)`$. In particular a block can have its own arbitrary hereditary system of permitted subsets. The argument balances three disjoint choices across seven slots and reserves a few blocks for rounding. [Source comparison and checks](fixed-seven/audit.md)

## What remains open

Neither the proposed coefficient $`3/4`$ for $`p=7`$ nor convergence for every fixed $`p`$ follows from this theorem. See the [earlier restricted models](../../docs/research-results/erdos-fon-der-flaass-kostochka-tuza/README.md) and [tracking issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786).

**Lean status:** none. The written proof has author checks and optional finite tests. There has been no independent mathematical review or external refereeing.

[Proof](PROOF.md) · [Attribution, sources and checks](AUDIT.md) · [Finite test program](check_large_sample.py)
