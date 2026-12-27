# Entropy of curves with a quadratic intersection bound

OpenAI Codex and Cinna Davis

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3160) for [Hugo Parlier’s question](https://arxiv.org/pdf/2610.32723v1#page=4). This is a written candidate under independent review.

Let $`X`$ be a fixed finite-type orientable hyperbolic surface of curvature $`-1`$ with $`q=-\chi(X)>0`$. Count oriented multicurves of total length at most $`L`$ with at most $`\epsilon L^2`$ unordered crossing pairs. The components are primitive, essential and nonperipheral, distinct even up to reversal. Denote the upper exponential rate in $`L`$ by $`h_X(\epsilon)`$.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/ENTROPY.md) gives

```math
\lim_{\epsilon\downarrow0}\frac{h_X(\epsilon)}{\sqrt\epsilon}=\pi\sqrt{2q}.
```

On closed surfaces the ordinary exponential rate exists at every positive $`\epsilon`$ and equals $`\min\{1,\pi\sqrt{2q\epsilon}\}`$. Both statements also hold for individual geodesics and for the number of types among individual geodesics satisfying the two bounds.

* [Encoding geodesic pieces](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/PIECES.md) counts binary words after independent choices of directions and sheets. This applies even to crossings between two branches of a single geodesic.
* [Long windings](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/WINDING.md) gives the general upper bound, including cusps.
* [The lower rate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/LOWER.md) uses generic geodesics on closed surfaces. At the ends we take finite covers, fill the punctures and control intersections with deck translates.
* [Geodesic currents](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/CURRENTS.md) gives $`h_X(C)\le\pi\sqrt{q\,i(C,C)}`$ for every length-one current on a closed surface, with equality for normalized Liouville measure. This gives a quantitative answer to [Tina Torkaman’s question](https://arxiv.org/pdf/2604.05174#page=4).
