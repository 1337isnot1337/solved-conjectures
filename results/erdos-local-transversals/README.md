# Sharp large-sample bounds for local transversals

**Partial theorems for the [Erdős–Hajnal–Tuza problem](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf).** Let $`f(k,p,r)`$ denote the largest transversal number of a family of $`k`$-element sets in which every subfamily of at most $`p`$ sets can be met by at most $`r`$ vertices. For $`r=2`$ and for $`r=3`$,

```math
 f(k,p,r)=(1+o(1))\frac{k}{p^{1/r}}
 \qquad\text{if }p\to\infty\text{ and }k/p^{1/r}\to\infty .
```

There is no restriction on the ground set or on the relative rates of growth. Complete uniform families attain the leading term. Both proofs also give the adjustment necessary if one tests exactly $`p`$ sets and admits smaller families.

## The witness bounds

Suppose no $`T`$ points meet every member. Each time we specify up to $`T`$ points, we can select a member missing all of them. Our aim is to eliminate all possible transversals of size $`r`$ using as few selections as possible. Both bounds give $`(1+o(1))(k/T)^r`$ selections when $`T`$ and $`k/T`$ grow.

- **Two points.** The [quantitative proof](PROOF.md) bounds frequent and infrequent vertices together, then uses an array of lines for the remaining pairs. [Attribution and checks](AUDIT.md) · [Test program](check_large_sample.py)
- **Three points.** The [three-point proof](THREE-POINT.md) first separates a set almost forced into the selected members. A quadratic array covers triples in that set and also handles certain triples with an external point. [Sources and checks](THREE-POINT-CHECKS.md) · [Test program](check_three_point.py)

## What remains open

Neither the proposed coefficient $`3/4`$ for seven sets nor convergence for each fixed sample size in [Erdős 644](https://www.erdosproblems.com/644) follows. The full extremal function is also outside these conclusions. See the [earlier restricted models](../../docs/research-results/erdos-fon-der-flaass-kostochka-tuza/README.md) and [tracking issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786).

**Verification.** Both are written proofs with author review and finite cross-checks. No independent mathematical review, external refereeing or Lean verification has been performed.
