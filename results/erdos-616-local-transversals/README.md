# Erdős–Hajnal–Tuza local transversal problem

**Partial result on [Erdős 616](https://www.erdosproblems.com/616).**
Let every edge have $r\ge3$ vertices. Suppose any nonempty collection
of edges spanning at most $3r-3$ vertices has a common vertex. A
transversal is a set of vertices meeting every edge. The
[linear error proof](LINEAR-ERRORS.md) gives the following upper bound for the minimum
size of a transversal.
```math
 \tau\le\left\lceil\frac{r+2}{5+10^{-8}}\right\rceil .
```

For the leading coefficient this is a small explicit improvement on
the upper bound $1/5$ of [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q).
Their lower construction has coefficient $3/16$. The optimum is open.

**Earlier finite bounds.** [Adam Henriksson’s AI-generated 8 December draft](https://zenodo.org/records/24988207/files/Erdos-616-local-transversals.pdf#page=1) gives $`1+\lfloor3r/16\rfloor\le t(r)\le\lceil r/5\rceil`$ for the largest possible transversal number. It reports ten more exact values by retaining the rounding in the lower construction, and a finite formula for each rank. Its upper bound retains the leading coefficient $`1/5`$. The author asks for further verification.

[Katsutoshi Hashimoto’s 23 December archive](https://zenodo.org/records/25547808) reports Lean formalizations of monotonicity, threshold results, projective-plane examples and classical Erdős–Hajnal–Tuza bounds. These have different targets from the linear error estimate here.

**Subsequent bounds.** The estimate above dates to 12 December. [Javi Lopez’s written improvement](https://github.com/Javilop/erdos-616-local-transversals/blob/631228a3000f41fd2d9c999e0155cd0579610341/README.md#L11-L22) on 22 December replaces $`10^{-8}`$ in the denominator by $`10^{-5}`$. [Diego Roldan and Nanø Labs](https://github.com/nanolabs-studio/erdos-616-series-and-bound/tree/ce042f2d95b3b8491de7923904319440b61db64e) give $`\lceil40000(r+2)/200001\rceil`$. [Erdős Problem a Day](https://erdosproblemaday.com/submission/uk2ps5) reports rebuilding the Lean proofs of this bound and $`T(5t+1)\le t`$ for $`t\ge7`$ on 23 December. [Tony Montero Canete](https://github.com/mocca95/erdos-616-local-transversals/blob/bf87b12f115e7ef9b7fd73c0acf55764f4fd7364/output/pdf/paper.pdf) reports $`\lceil5500(r+2)/27501\rceil`$. On 28 December [Juan Camilo Osorio Oviedo](https://github.com/osvo/erdos-616-adaptive-exclusions/tree/790892853f6f9a91509de9512ac6f86b430af9a3) reported $`\lceil3200r/16001\rceil`$ for every $`r\ge3`$. The Lean verification below covers the project’s estimate.

The proof finds three sets of vertices that are nearly contained in
many edges. Two tests with representative edges keep the error linear
when comparing these sets. A [symmetry of the possible splits](SPLIT-SYMMETRY.md)
then gives four edges with empty intersection and too small a union.

The [first explicit bound](PROOF.md) used $`10^{-28}`$ and a
[different finite lemma](FINITE-ROWS.md). Its [source audit](AUDIT.md)
and [numerical checks](check.py) remain available.

**Lean status:** full for the bound above.
[`Erdos616LocalTransversals.lean`](../../lean/Conjectures/Erdos616LocalTransversals.lean)
proves it with only the standard axioms. The older finite lemma is not
formalized. See the [formalization scope](FORMALIZATION.md).

The [author checks](LINEAR-AUDIT.md) include
[finite diagnostics](check_linear_errors.py). Neither written proof
has had independent mathematical review.
[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

If you use this work, please cite [the project](https://itsdavis.com/)
and [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-616-local-transversals/LINEAR-ERRORS.md)
and credit the original authors for their results. For author context,
see Cinna Davis on [GitHub](https://github.com/1337isnot1337)
and [X](https://x.com/1337isnot1337).
