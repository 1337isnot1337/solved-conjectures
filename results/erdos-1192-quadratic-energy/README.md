# Energy and coverage in Erdős’s square-mean basis problem

**Two partial results.** We determine how many signed translates of a higher Sidon set are needed to cover the group in a family of classical constructions. We also determine a sharp energy threshold for polynomial graphs. The general existence problem remains open.

## How many translates suffice?

Let $B$ be a Bose–Chowla or projective Singer set over a field of size $q$, or the moment curve in dimension $r$ over a field of characteristic greater than $r$. For any fixed order $`r\ge 3`$, one needs on the order of $`(\log q)^{1/r}`$ translates of $B$ and $-B$ to make a basis of order $r$. Among covering unions in this family the least order-$`r`$ energy is of order $`|G|(\log q)^2`$, where $G$ is the ambient group.

The proof counts simultaneous splitting conditions for interpolating polynomials. For example, in order three the union of $B$ and $-B$ misses a fraction of the group tending to $`25/144`$ in its triple sumset. Even a bounded number of translated copies leaves a positive proportion uncovered.

[Signed translates proof](SIGNED.md) · [Sources and checks](SIGNED-REVIEW.md) · [Finite tests](check_signed.py) · [Larger counts](signed_counts.cpp)

**A later use of the construction.** [Carlos Ibáñez Sánchez](https://zenodo.org/records/25484960/files/Casibus_Erdos_1192.pdf#page=1) bounds simultaneous residue collisions using additive energy. His [Appendix B](https://zenodo.org/records/25484960/files/Erdos_1192_Sharpness.pdf#page=1) adapts this project’s random prefix tables to show sharpness of a finite exception exponent under size and energy hypotheses alone. Those examples need not form bases. The existence question remains separate.

**A constraint on integer bases.** [C. M. Hong, Theorem 4](https://zenodo.org/records/25606644/files/Signed_Sums_and_the_Square_Mean_of_Additive_Bases.pdf#page=4) gives a lower bound greater than $`60.01`$ for the upper mean square of ordered representation counts at order three. A finite lower bound still permits the finite upper mean square sought in [Erdős #1192](https://www.erdosproblems.com/1192).

## How much nonlinearity is necessary?

How many nonquadratic coordinates does a finite-field construction need to meet the square-mean bound for an additive basis?

**Partial result.** For order $r\ge 3$ and $d$ input variables over a prime field, set $k=\min(d,r-1)$. The exact threshold for the energy estimate is

```math
 h_* = k(r-1)-\frac{k(k+1)}2 .
```

Below this threshold, even allowing errors whose $r$-fold sum has at most $p^h$ values costs a factor of at least $`p^{h_*-h}`$ in energy. The loss survives encoding the field coordinates as integer digits. Matching graphs exist using polynomials of degree at most $r$, and cubics suffice for $d\ge 2r-4$. At order three, one nonquadratic coordinate is necessary and sufficient in every input dimension.

**What remains open.** [Erdős’s problem](https://www.erdosproblems.com/1192) asks for an asymptotic additive basis of each order with a linear bound on the sum of squared representation counts. The graphs above give the required energy bound at the threshold. A single graph has too few unordered sums to cover the group. A construction giving both coverage and the energy estimate is still needed.

[Graph theorem](PROOF.md) · [Sources and author checks](REVIEW.md) · [Finite checks](check_algebra.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/802)

**Lean status:** partial. [`Erdos1192QuadraticEnergy.lean`](../../lean/Conjectures/Erdos1192QuadraticEnergy.lean) and its submodules prove the graph theorem with only the standard axioms and no assumed theorem. The signed translates theorem is not formalized. See the [formalization scope](FORMALIZATION.md).

These written proofs have had author self-review only, with no independent review.

**Credit.** OpenAI Codex and Cinna Davis. If you use either result, please cite [Cinna Davis](https://itsdavis.com/) and the relevant [signed translates proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1192-quadratic-energy/SIGNED.md) or [graph proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1192-quadratic-energy/PROOF.md), and credit [Erdős’s original question](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11).
