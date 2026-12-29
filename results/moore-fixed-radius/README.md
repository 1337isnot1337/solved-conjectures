# Biggs and Ito’s even-girth question and fixed-radius Moore bounds

[Even girth](EVEN.md) · [Odd girth and diameter](PROOF.md) · [Sources and checks](SOURCES.md) · [Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415)

How close can a graph of high degree come to the Moore bound? We hold the girth or the diameter fixed and let the degree $`d`$ tend to infinity. The results concern the **additive** difference in the number of vertices.

## Even girth

[Biggs and Ito (1980), p. 1](https://doi.org/10.1017/S0305004100057303) ask whether the minimum excess tends to infinity at each fixed even girth outside $`\{4,6,8,12\}`$. The [answer is yes](EVEN.md). For minimum degree at least $`d`$ and girth at least $`2h`$, the excess is

```math
|V(G)|-2\sum_{a=0}^{h-1}(d-1)^a.
```

At every fixed even girth from fourteen on we obtain a lower bound by a positive power of $`d`$. Girth ten needs a separate argument using the two clusters obtained after squaring the adjacency eigenvalues.

[Filipovski, Corollary 3](https://arxiv.org/pdf/2612.29653#page=3) shows that at any even girth a regular graph of sufficiently small relative excess must be bipartite. In particular, at girths eight and twelve [all cages of sufficiently large degree are bipartite](https://arxiv.org/pdf/2612.29653#page=4) (Corollary 4). These two girths are exceptions in Biggs and Ito’s question. The excess bounds above apply also to bipartite graphs at the indicated girths.

**A related Biggs–Ito question.** [Adriaensen, Bamberg and Williford](https://arxiv.org/pdf/2611.17855v1#page=1) study regular antipodal planes, the case of nearly generalized triangles. The corresponding bipartite graphs have girth six, one of the excluded girths above. The fixed-girth result here gives no obstruction in that case.

On p. 2 they also ask about the smallest **positive** excess for girths six, eight and twelve. We prove growth at eight and twelve. The method isolates the part of the adjacency spectrum on which the matrix of missing endpoints is nonzero. An integer determinant and a trace estimate give incompatible bounds on its mass near zero. Girth six remains open here.

The same proof works for the defect below the bipartite Moore bound at diameter at most $`h`$ and maximum degree at most $`d`$. In both settings, for $`h=4,5,6`$ a positive gap is at least $`\tfrac14(\log(d-1))^{1/8}`$ for all sufficiently large $`d`$. When $`h=5`$ we also exclude zero. When $`h\ge7`$ the gap is at least a positive power of $`d`$.

## Odd girth and diameter

Let $`M(d,k)=1+d\sum_{a=0}^{k-1}(d-1)^a`$. The [companion theorem](PROOF.md) gives, for every fixed $`k\ge3`$, an exponent $`\eta_k\gt0`$ such that for all sufficiently large $`d`$,

- graphs of minimum degree at least $`d`$ and girth at least $`2k+1`$ have order at least $`M(d,k)+d^{\eta_k}`$,
- graphs of maximum degree at most $`d`$ and diameter at most $`k`$ have order at most $`M(d,k)-d^{\eta_k}`$.

The new cases are $`k=4`$ and all $`k\ge6`$. [Garbe](https://arxiv.org/abs/2611.26037) already proves stronger estimates for $`k=3,5`$ than this general argument requires. Our proof combines integer discriminants of large irreducible factors with traces of small factors. Together these would force rational spectral weights at an endpoint of a path, which are impossible in the new cases.

At diameter three the [written six-sevenths bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/moore-fixed-radius/diameter-three/SEQUENCES.md) gives a defect of at least $`(8^{-5/7}-o(1))d^{6/7}`$. The proof moves an entire sequence of repeated pairs to neighboring vertices. When its ends are adjacent, the moved sequence uniquely determines the original one. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/moore-fixed-radius/diameter-three/SEQUENCES-AUDIT.md) records two independent internal readings. The six-sevenths bound has no Lean verification.

The earlier [trace norm bound](diameter-three/TRACE-NORM.md) improves the square-root defect estimate of Garbe's Theorem 1.3 to $`\Omega(d^{4/5})`$. It controls the multiplicities of repeated paths by grouping them according to their first two edges. The [linear bound](https://arxiv.org/pdf/2611.26037v1#page=21) remains open. See the [supplement](diameter-three/README.md) for the earlier entropy bound and the verification record.

These results leave open the fixed-degree problems of Bollobás, the existence of a degree-57 Moore graph of diameter two and the best exponents of the gaps.

Written proofs with supplementary checks of [walk polynomials](check.py) and [excess matrices](check_even.py). The written proofs have no external referee report.

## Lean verification

The graph statements quantify over every nonempty finite simple graph. For each fixed radius, the degree threshold works for all such graphs. The proofs derive regularity when the gap is small.

* [Even girth and bipartite diameter](../../lean/Conjectures/MooreEvenFinal.lean). For h = 4, 5, 6 the logarithmic bound applies to positive gaps. At h = 5 the proof also rules out equality in the Moore bound. At [every h ≥ 7](../../lean/Conjectures/MooreEvenResult.lean) both gaps grow at least as a positive power of the degree. The [bipartition](../../lean/Conjectures/MooreGapSmall.lean) follows from the girth and small excess hypotheses.
* [Odd girth and unrestricted diameter](../../lean/Conjectures/MooreUniformResult.lean). For each fixed k ≥ 3, one positive exponent works for both excess and defect. Garbe has priority at k = 3 and 5. The formal proof treats these within the uniform argument using a trace estimate and a higher-order expansion of the cluster centres.
* [Diameter three](../../lean/Conjectures/MooreNormResult.lean). The defect is at least a positive constant times the four-fifths power of the degree. The proof uses [path counts](../../lean/Conjectures/MooreRouteResult.lean) and [orthogonal matrix estimates](../../lean/Conjectures/MooreRectResult.lean). The linear lower bound remains open.

For h ≥ 7 the formal argument uses [doubling identities](../../lean/Conjectures/MooreDoubleResult.lean) for simultaneous rational approximations. This avoids the appeal to Roth’s theorem in the written proof. At girth ten it works on both parts of the graph together. The [trace estimate](../../lean/Conjectures/MooreKernelTrace.lean) only counts nonzero eigenvalues.
