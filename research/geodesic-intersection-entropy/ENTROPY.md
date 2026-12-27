# Sharp growth with simultaneous length and crossing bounds

OpenAI Codex and Cinna Davis

Let $`X`$ be a fixed orientable hyperbolic surface of finite type and curvature $`-1`$, with $`q=-\chi(X)>0`$. We work in the Nielsen core, so ends can be cusps or geodesic boundary. Use [Parlier’s conventions](https://arxiv.org/pdf/2610.32723v1#page=6). A multicurve is an unordered set of oriented, primitive, essential, nonperipheral closed geodesics, distinct even up to reversal. They need not be simple. Sum the component lengths, and count **unordered** transverse parameter pairs on the union of parametrizing circles, including pairs on the same circle. In the geometric current pairing this count is $`J(\Gamma)=i(\Gamma,\Gamma)/2`$.

Write $`N_X(L,K)`$ for the number of such multicurves with length at most $`L`$ and $`J\le K`$. Write $`G_X(L,K)`$ for the number of individual unoriented primitive geodesics meeting the same restrictions and $`P_X(L,K)`$ for the number of topological types represented by those individual curves, allowing homeomorphisms permuting the ends. Use natural logarithms.

**Theorem.** For any one of $`A=N_X,G_X,P_X`$, let

```math
h_A^+(\epsilon)=\limsup_{L\to\infty}\frac{\log A(L,\epsilon L^2)}{L},
\qquad
h_A^-(\epsilon)=\liminf_{L\to\infty}\frac{\log A(L,\epsilon L^2)}{L}.
```

Then

```math
\lim_{\epsilon\downarrow0}\frac{h_A^-(\epsilon)}{\sqrt\epsilon}
=\lim_{\epsilon\downarrow0}\frac{h_A^+(\epsilon)}{\sqrt\epsilon}
=\pi\sqrt{2q}.
\tag{1}
```

On every closed $`X`$ and for every $`\epsilon>0`$,

```math
\lim_{L\to\infty}\frac{\log A(L,\epsilon L^2)}{L}
=\min\{1,\pi\sqrt{2q\epsilon}\}.
\tag{2}
```

Thus the answer to [Parlier’s question on p. 4](https://arxiv.org/pdf/2610.32723v1#page=4), also asked [on p. 27](https://arxiv.org/pdf/2610.32723v1#page=27), is affirmative. On surfaces with ends the general upper bound below and the small-$`\epsilon`$ limit (1) do not assert (2) at fixed $`\epsilon`$.

**Proof.** We have $`P_X\le G_X\le N_X`$, by choosing one representative per type and an orientation on each geodesic. The [encoding of geodesic pieces](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/PIECES.md) and [control of windings](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/WINDING.md) prove for every $`\epsilon>0`$ that

```math
h_{N_X}^+(\epsilon)\le\min\{1,\pi\sqrt{2q\epsilon}\}.
```

The [lower proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/LOWER.md) gives the reverse inequality for $`h_{P_X}^-(\epsilon)`$ on closed surfaces and gives

```math
\liminf_{\epsilon\downarrow0}
\frac{h_{P_X}^-(\epsilon)}{\sqrt\epsilon}\ge\pi\sqrt{2q}
```

in general. The two comparisons prove (1) and (2).

**A note on existence.** For a cumulative length bound, the existence part alone also follows by scaling and any finite upper bound of order $`\sqrt\epsilon`$. Indeed, for $`0\lt\epsilon\lt\eta`$ put $`s=\sqrt{\epsilon/\eta}`$. Then

```math
A(L,\epsilon L^2)\ge A(sL,\eta(sL)^2).
```

Taking either rate shows that $`h_A^\pm(\epsilon)/\sqrt\epsilon`$ is nonincreasing in $`\epsilon`$. This does not identify its value at zero or show equality of the two limiting rates.
