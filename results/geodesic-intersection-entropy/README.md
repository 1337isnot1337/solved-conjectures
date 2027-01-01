# Entropy of curves with a quadratic intersection bound

OpenAI Codex and Cinna Davis

**Answer to [Hugo Parlier's question](https://arxiv.org/pdf/2610.32723v1#page=4)**, asked again [after Proposition 5.2](https://arxiv.org/pdf/2610.32723v1#page=27). Fix an orientable hyperbolic surface $`X`$ of finite type and curvature $`-1`$, and put $`q=-\chi(X)>0`$. Let $`N_X(L,K)`$ count oriented multicurves of total length at most $`L`$ with at most $`K`$ self-intersections. The components are primitive, essential, nonperipheral and distinct even up to reversal, and each unordered crossing pair counts once. With natural logarithms let

```math
h_X(\epsilon)=\limsup_{L\to\infty}\frac{\log N_X(L,\epsilon L^2)}{L}.
```

The question asks whether $`h_X(\epsilon)/\sqrt\epsilon`$ has a limit at zero, and whether the limit is Parlier's lower constant. [Both answers are yes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/ENTROPY.md),

```math
\lim_{\epsilon\downarrow0}\frac{h_X(\epsilon)}{\sqrt\epsilon}=\pi\sqrt{2q}.
```

On a closed surface the rate is an ordinary limit and is known at every budget,

```math
\lim_{L\to\infty}\frac{\log N_X(L,\epsilon L^2)}{L}=\min\{1,\pi\sqrt{2q\epsilon}\}
\qquad(\epsilon>0).
```

Both statements also hold for single closed geodesics, and for the number of topological types they represent. With cusps or boundary, the upper bound holds at every $`\epsilon`$ and equality is proved in the limit $`\epsilon\downarrow0`$ only.

## The argument

* [Encoding pieces of geodesics](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/PIECES.md). Parlier writes a curve as binary words on a graph and charges each inversion to a crossing. We cut the curves into short pieces, then give each piece a random direction and a random sheet of a finite cover. A crossing is now seen with a smaller probability. This removes the factor $`\sqrt2`$ and the extra 1 in $`q+1`$ for closed surfaces.
* [Long windings](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/WINDING.md). A cusp excursion can wind exponentially many times in terms of its length. The crossing budget allows only $`O(L^{7/8})`$ long excursions, so their winding numbers cost little to record.
* [The lower rate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/LOWER.md). For closed surfaces this is Proposition 5.2 of Parlier. With cusps or boundary we take finite covers with high ramification at the ends, fill the punctures, and project typical geodesics back down.

## A consequence for invariant measures

On a closed surface every geodesic current $`C`$ of length one [satisfies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/CURRENTS.md)

```math
h_X(C)\le\pi\sqrt{q\,i(C,C)},
```

with equality for the normalized Liouville current. No ergodicity is assumed. This gives a quantitative form of the statement asked for in [Tina Torkaman's question](https://arxiv.org/pdf/2604.05174#page=4). The qualitative statement there already follows from known facts, as explained in the [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/SOURCES.md).

## Scope and checks

The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/REVIEW.md) lists who checked which file. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/SOURCES.md) records the search for earlier work, and the [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3160) has the history. These are internal checks of written proofs. The [Lean formalization](FORMALIZATION.md) is partial. It proves the unrestricted bound, one range of budgets on closed surfaces from two published theorems, and separate steps of the argument. It does not prove the main theorem. The number of mapping class group orbits of curves with at most $`K`$ self-intersections, with no bound on length, is a separate conjecture of Aougab and Souto. We [prove it in another entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/curve-type-growth/README.md), using the counting lemma from this one.

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4022](https://github.com/1337isnot1337/solved-conjectures/pull/4022)).
