# Review of the two partial theorems for Erdős 1033

**11 December 2026. Written proof and exact arithmetic checks. No independent review, external refereeing or Lean formalization.** The [temporary owner instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) allows publication with that disclosure. The [source audit](sources.md) records earlier work and limitations.

The cut argument first appeared in [87de58e8b](https://github.com/1337isnot1337/solved-conjectures/commit/87de58e8b4f87d476195e7d5830c75661deed23c). The local argument followed in [db7f6d151](https://github.com/1337isnot1337/solved-conjectures/commit/db7f6d1514711e7b7e96cc1278cafeaf49bf5e5f). Development and mathematical self-review by OpenAI Codex in Cinna Davis's research project. Credit for the prior examples and optimization belongs to the authors listed in the [source notes](sources.md).

## Points checked in the argument

1. **Ambient degrees.** Every degree and every mass has the same denominator, the order of the original graph. Internal edge integrals on a single class count both orientations. The threshold $`e(G)\gt n^2/4`$ corresponds to normalized mean degree strictly above $`1/2`$.
2. **Coverage.** The cut argument proves a statement about an exterior edge and the mean on an independent set. To infer a triangle of that sum, one needs a suitable common neighbor. We checked that the proof uses that hypothesis only in this implication. The local theorem does not invoke it.
3. **Charging.** For positive excess $`z`$ the amount sent per unit mass is at least $`z`$. On the receiving side the negative term in (1) of the [cut proof](cut.md) comes from a set of mass at least $`c+s`$, not just one edge. The essential supremum argument uses only almost-everywhere bounds. The cases $`s=0`$ and $`c\le0`$ have separate arguments.
4. **Scalar domain and equality.** The inequality $`D\ge1/2`$ supplies the upper side of the feasible polygon. The sign of the Hessian determinant dictates when a boundary check is needed. The optimized double root determines the four masses. Rational block approximations preserve a strict excess of edges only after perturbing the final weight.
5. **Arbitrary supports in the local theorem.** The forbidden pairs follow from strict degree gaps and common-neighbor counts. They are not assumed absent. The proof bounds the two triangle averages even if all the missing edges are concentrated in a small set. It replaces the possibly small internal edge integral on $`W`$ by a coefficient bounded away from zero, using convergence of the class mean.
6. **Exceptional vertices.** The estimate $`r\int_i |d-D_i|=o(r)`$ is uniform in the location of the exceptional edges. It does not require an upper bound on the ratio of the within-class error to $`r`$. The final cases use only the three pairs known to become complete. The term $`o(J+r)`$ is zero if both errors vanish. The equality calculation retains the variance terms, which must then vanish individually.

## Reproduction

Run `python3 -I -B check.py` in this directory in a Python environment containing SymPy 1.14.0. The check uses exact rational operations, polynomial reduction and root counts. It verifies the scalar identities, signs and root brackets, the feasibility of the four classes, the derivatives of the mass function, and positive margins on the four edge losses. Replayed successfully with Python 3.12 and SymPy 1.14.0. The script checks algebra used in the proof. It does not automate the extremal or limiting argument.

The [remaining issue](https://github.com/1337isnot1337/solved-conjectures/issues/1361) is to rule out globally different degree distributions or exhibit a better example. These partial results do not change the solved-conjecture count.
