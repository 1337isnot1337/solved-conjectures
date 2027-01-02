# Strong colorability at fixed partition width

**Partial result on the [strong colorability conjecture](https://www.openproblemgarden.org/op/strong_colorability).**
How many colors always suffice for a graph of maximum degree at most
$d$ if each part of a given partition into sets of at most $k$ vertices
must receive distinct colors? Write $F(k,d)$ for this worst-case
number. Uniformly over integers $`k\ge d\ge1`$, as $k$ grows,
```math
 F(k,d)=(1+o(1))\max\{k,2d\}.
```
There is no restriction on the graph order or the number of neighbors
of one vertex in another part. The [fixed-width argument](AUDIT.md)
also gives the matching lower examples.

At width $2d$ this gives $`2d+o(d)`$ colors. The conjecture asks
for exactly $2d$. The extra colors matter because increasing the
width changes the family of partitions to be colored. The strong
chromatic number problem remains open.

## Proof and checks

1. The [local sampling theorem](LOCAL.md) gives partial independent
   transversals with uniform average selection probabilities in each
   part. Once the type and deterministic parameters are fixed, a
   vertex uses only nearby independent randomness.
2. The [packing argument](PACKING.md) uses independent samples in
   balanced batches. Even on graphs of arbitrary order, the remaining
   uncolored set is simultaneously small in every part and neighborhood.
3. The [palette estimate and author checks](AUDIT.md) explain how to
   finish with a small extra palette, including at the exact width
   $2d$. See the [finite checks](check.py) for the search operations.

**Lean status:** full for the theorem above and the three notes. The
[Lean formalization](FORMALIZATION.md) assumes no published theorem. The
written proof has no independent mathematical review. [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1770)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4042](https://github.com/1337isnot1337/solved-conjectures/pull/4042).

If you use this work, please cite [the project](https://itsdavis.com/)
and [the specific result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/strong-colorability)
and credit the original authors for their contributions. For author
context see Cinna Davis on [GitHub](https://github.com/1337isnot1337)
and [X](https://x.com/1337isnot1337).
