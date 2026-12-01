# Erdős #132: a compact patch inside a noncompact rational class

**Partial, asymptotic, and unreviewed.** The [Erdős–Pach conjecture](https://www.erdosproblems.com/latex/132) asks whether any set of at least five planar points has a positive subdiameter length occurring on at most as many unordered pairs as there are points.

Fix constants $C,\eta>0$. Normalize the $N$-point set $P$ by a similarity. Let $K=\mathbb Q(i\sqrt3)$ and $E$ be the Eisenstein lattice. Suppose $P$ has an outsider to $K$, put $T=P\cap K$, and assume $T$ contains a subset $S\subset E$ of diameter at most $C\sqrt N$. Write $s_N=|S|/N$ and $t_N=|T|/N$. The conjecture holds for all sufficiently large such configurations if
```math
2s_N+t_N^2\ge 1+\eta .
```
There is no restriction on $T\setminus S$ or on the original positions or fields of the outsiders. For example, a patch of size $N/3$ suffices if the whole rational class has density strictly greater than $1/\sqrt3$ by a fixed margin. This replaces the assumption that the entire rational class is one compact patch in the [previous chord-budget proof](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7309299716).

## 1. The same outsider structure from a smaller patch

Suppose there is an unbounded counterexample sequence. Write $L=\sqrt N$, pass to limits $s_N\to s$, $t_N\to t$, and put $k=1-t$. Here $s>(1-t^2)/2$ and $s\le t$, hence $t>\sqrt2-1$. The total irrational squared-length palette has at most $((1-t^2)/2+o(1))N$ labels: no pair within $T$ contributes, and all labels except at most one must have multiplicity at least $N+1$. Apply the residue, reflection and clustering arguments of [the preceding proof](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7309299716), using only $S$ to generate pin palettes. For clarity, all of those arguments require only that this total budget be strictly below $sN$ by a fixed margin:

- A rank-two residue row from a pin, or two distinct rank-one rows together, would contribute at least $|S|-O(L)$ irrational labels. Thus there is one common rank-one row, and outsiders are $A_p+\theta B_p$ with $A_p,B_p\in K$ for one irrational $\theta$.
- The pinned palette has at least $|S|-O(L)-|S\cap r_p(S)|/2$ labels, where $r_p$ is reflection about $A_p+\mathbb R B_p$. Therefore the reflection overlap is linear in $N$. Since $S$ is a compact $E$-patch, only a fixed finite list of reflection directions is possible (the common-site lattice has spacing $|U|$ where $U/V$ is the reduced Eisenstein rotation coefficient).
- Each pin also has at least $(|S|-O(L))/2$ labels, so every two pins share linearly many. The coefficient of $\theta^2$ gives a common radical norm $`M=\|B_p\|^2`$ if $1,\theta,\theta^2$ are independent over $\mathbb Q$. In the quadratic case use the [uniform two-pin conic bound](132-quadratic-shell.md), which gives only $O_\varepsilon(L^{3/2+\varepsilon})$ shared labels for unequal radical norms.
- With equal norms, sharing a label means $x'-A_q=U(x-A_p)$ for some orthogonal $U$ carrying $B_p$ to $B_q$ and for $x,x'\in S$. Fixing $p$ restricts $A_q$ to a compact translate of $E+UE$ for one of boundedly many possible maps $U$. Thus each of boundedly many nonzero coefficient classes is a union of boundedly many compact rational lattice patches. No such claim is made about $T\setminus S$.

If $t=1$, any outside pin already contradicts the global irrational budget, so assume $k>0$.

## 2. Noncompact rational points cause only subquadratic off-type pollution

On positive irrational labels from two compact coefficient classes, write $`\tau=\|B_i-B_j\|^2`$ for the type. The corresponding rational displacements lie in boundedly many compact patches each in a translate of a lattice commensurable with $E$. Use the same palette bound as in the preceding proof: by [Ruzsa](https://doi.org/10.1007/BF01302969), distinct labels from a class pair of limiting masses $b,c$ number at least $(\max(b,c)+2\min(b,c))N/2-o(N)$, provided at least one mass is positive and both classes are occupied. Indeed the sumset is two-dimensional since a positive-mass compact class is noncollinear; only $O(L)$ displacements are on the rational-label line, and at most two displacements give any one irrational label. For the pair involving the rational class we generate this palette from $S$, not all of $T$. Other compact types overlap this palette in only $o(N)$ labels: different types have different $\theta^2$ coefficients in the nonquadratic case; in the quadratic case apply the conic bound to their displacement patches. Drop those overlapping labels.

Pairs from $T\setminus S$ to outsiders have type $M$. If the chosen palette is type $M$, count them in the full star budget $tkN^2+o(N^2)$. Otherwise their labels are disjoint in the nonquadratic case. In the quadratic case, for each $z\in T\setminus S$ and each compact outside patch with coefficient $B$, regard these edge labels as distances from the pin $z-\theta B$ to the rational patch. Its radical norm is $M$, different from the norm $\tau$ of the chosen palette's displacement patches, so at most $O_\varepsilon(L^{3/2+\varepsilon})$ labels overlap and each has at most two preimages in the patch. The bound is uniform in $z$, even when it is arbitrarily far away or has an arbitrarily large denominator. Summing over $z$ and over the bounded number of patches gives $O_\varepsilon(NL^{3/2+\varepsilon})=o(N^2)$ extra pairs, choosing $\varepsilon<1/2$. Pairs inside the rational class never contribute.

For two **positive-density** compact classes the palette bound improves to $(\max(b,c)+3\min(b,c))N/2-o(N)$. Use [Mudgal, Theorem 1.4](https://arxiv.org/abs/2110.11300), in dimension two. In a fixed rational projection direction, each class has $O(L)$ projection positions across its compact patches, and has $\Omega(N/L)$ positions since each line has $O(L)$ points. Hence both projection counts tend to infinity, the coefficient of the smaller class in the sumset bound tends to three, and its additive projection-count error is $o(N)$. The rational-label and other-compact-type deletions remain $o(N)$.

## 3. Weighted chord budgets

Pass to a subsequence with fixed normalized shell pattern and convergent class masses. Let $a>0$ be the largest outsider mass. A fixed chord length on a circle has degree at most two on the coefficient classes, so any type's outsider edge budget is at most $ak$ in units of $N^2$. For type $M$ add $tk$ for the full rational star. Every positive palette-vs-budget gap below contradicts the assumption of only one rare label; the diameter costs at most one label and off-type contamination costs only $o(N^2)$ pairs.

- **$`t\ge1/2`$, some positive-mass class at a nonradius chord from the largest.** For its mass $b>0$, the pair supplies at least $a/2+b>ak$ labels in units of $N$. Use that type.
- **$`t\ge1/2`$, no such class.** All positive-mass classes lie at the largest class and possibly its two neighbors at angular gaps $\pm\pi/3$. The outsider radius graph on these classes is a star, with budget $a(k-a)$ and $a\ge k/3$. Use the type $M$ palette from $S$ and the largest class. If $a\le s$, its strengthened bound gives gap
```math
s/2+3a/2-tk-a(k-a)
\ge s/2-k(14t-5)/18
>19k^2/36.
```
The last strict inequality uses $s>k(1+t)/2$. If $a\ge s$, even the weaker radius palette yields gap at least $s-tk+(t-1/2)a>0$ since $s>k(1+t)/2\ge tk$; this uses the generic bound $ak$ instead of the star bound.
- **$`t<1/2`$, $a\ge1/8$.** Use radius type and the weaker palette bound. If $a\le s$, the gap is $s/2-tk+ta\ge s/2-(1-t^2)/4>0$, using $1-7t/2+3t^2=(1-2t)(1-3t/2)\ge0$. If $a\ge s$, the gap $s-tk+(t-1/2)a$ is at least $s-k/2>0$ because $a\le k$ and $t-1/2<0$.
- **$`t<1/2`$, $a<1/8$.** If there is a nonradius neighbor of the largest class with mass $b\ge a/10$, use that type: $a/2+b\ge0.6a>ak$ since $k<2-\sqrt2$. Otherwise only the largest and its two radius neighbors can have mass at least $a/10$. There must be at least six positive-mass classes: with five or fewer the total mass would be at most $3.2a<0.4<k$. Select a chord from the largest class of squared type other than $M,3M$, which eliminates at most four neighbors. All edges of that type have a light endpoint with mass less than $a/10$, since chords among the heavy classes have type $M$ or $3M$. Charge each edge to its opposite endpoint, breaking light-light ties arbitrarily; the degree-two bound gives weighted budget at most $ak/5<a/2$. The selected pair supplies at least $a/2$.

This proves the stated partial theorem. The density condition and the existence of a compact patch are not established for arbitrary counterexamples, and the pure rational case without an outsider is not covered.

**Check.** The [exact weighted diagnostic](132-partial-core.mjs) exercises 772 shell models and 502,558 class edges; each of the five branches is hit. This tests the weighted bounds, not the general conjecture. No independent review or Lean work.
