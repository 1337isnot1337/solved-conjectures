# Sharp large-sample bounds for local transversals

**Partial answer to the [Erdős–Hajnal–Tuza problem](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf).** Consider families of $`k`$-element sets in which every subfamily of at most $`p`$ members can be met by at most $`r`$ points. How many points might be needed to meet the whole family?

For every **fixed** positive integer $`r`$, the [general theorem](GROWING.md) determines the sharp leading term of the maximum transversal number,

```math
 f(k,p,r)=(1+o(1))\frac{k}{p^{1/r}}
 \qquad\text{as}\quad p\to\infty,\qquad k/p^{1/r}\to\infty.
```

There is no further growth restriction and no bound on the ground set. Complete families attain the leading term. Section 7 also treats tests on exactly $`p`$ members.

## How many members witness failure?

If no $`T`$ vertices meet every member, some subfamily of at most $`(1+o(1))(k/T)^r`$ members already needs more than $`r`$ points, provided $`T`$ and $`k/T`$ grow. Each selection can avoid $`T`$ specified vertices. The proof finds groups of vertices that become almost unavoidable after earlier groups have been excluded. It combines many such choices in one selection using polynomial interpolation and bounds the cost of repeated vertices and oversized selections.

* [General proof](GROWING.md) · [Sources, attribution and audit](GROWING-CHECKS.md) · [Finite checks](check_growing.py)
* [Quantitative two-point bound](PROOF.md) · [Two-point audit](AUDIT.md) · [Finite checks](check_large_sample.py)

## A fixed sample of seven

For $`r=2`$ and $`p=7`$, a [separate theorem](fixed-seven/README.md) proves the leading coefficient $`3/4`$ when containment of a member is determined by $`d`$ additive score thresholds on disjoint blocks and $`d^2`$ times the largest block size is $`o(k)`$. In particular a block can have its own arbitrary hereditary system of permitted subsets. The argument balances three disjoint choices across seven slots and reserves a few blocks for rounding. [Source comparison and checks](fixed-seven/audit.md)

## Remaining questions

Neither the proposed coefficient $`3/4`$ for **arbitrary** families at seven members nor convergence for each fixed sample size in [Erdős 644](https://www.erdosproblems.com/644) follows. See the [earlier restricted models](../../docs/research-results/erdos-fon-der-flaass-kostochka-tuza/README.md) and [tracking issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786).

**Lean status:** none. All three arguments are written proofs with author checks. There has been no independent mathematical review or external refereeing.
