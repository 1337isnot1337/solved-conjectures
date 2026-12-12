# Triangle-free correspondence packing

**Research handoff, 12 December 2026.** These are unreviewed proof drafts for [issue 1508](https://github.com/1337isnot1337/solved-conjectures/issues/1508). No solution to Conjecture 12 is claimed. No Lean work. The [source screen](sources.md) explains the scope of the [original problem](https://doi.org/10.1002/rsa.21181).

For each vertex form a square board of order $k$. The rows are the common indices of the colorings and the columns are the local colors. Complete each edge correspondence to a permutation and join cells in that correspondence in the same row. Between boards these conflicts form a matching, and the graph of boards is triangle-free. A conflict-free perfect matching on every board gives a full packing.

## Components

* [Gibbs partial packing](occupancy.md) gives a positive fraction of occupied slots at each vertex at the proposed scale, with different rows allowed at different vertices. A tree example shows why conditioning can spoil Hall's condition. Separate priority for this partial observation has not been established.
* [One round](round.md) develops the [previous worker's proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1508#issuecomment-7635810032), building on [the triangle-free guest argument](../abss-triangle-free-packing/PROOF.md). The pressure lost when high-load cells are removed pays for all such deletions over all rounds.
* [Simultaneous rectangle estimates](rectangles.md) retain the first cell on its old domain during a round. [Uniform upper bounds and matching](flow.md) give a simpler sufficient criterion.
* [Completion](completion.md) samples extra cells independently, discards both ends of each sampled conflict and uses Hall's theorem. This needs only small weighted pressure and a supply of cells across cuts.

## Draft assembly for a larger constant

Here is the proposed link between these lemmas. It needs a full audit, including uniformity of the error terms and the passage to all cuts. Take $k$ the ceiling of $C d/\log d$ for fixed $C>2$. Use the round notation with a sufficiently small fixed exponent $\varepsilon$ that $C(1-\varepsilon)>2$. Write $D=\log(k\mu)$ and choose constants

```math
1/(C(1-\varepsilon)) < b < 1/2,\qquad
f(p)=\sqrt{1-2b(1-p)} .
```

Aim to choose a doubly stochastic proposal matrix dominated by $w/(p f(p))$ at every step. Initially this holds with equality. For positive weights use the potential $g(w)=w\log(\mu/w)/D$, with $g(0)=0$. The weights are at least $1/k$ when positive, so $0\le g(w)\le w$. The deterministic cutoff can only improve the lower estimate

```math
\mathbb E g(u_a)\ge g(w_a)-w_a\log(1/P_a)/D,
\qquad
\log(1/P_a)\le (1+o(1))\theta H_a/(p f(p)).
```

Use only the stated cutoff and subsequent load pruning. For a rectangle $X$ of side lengths $x,y$ let $h=\max(x,y)$. Iterating (4) of [the rectangle estimate](rectangles.md) on any surviving rectangle gives

```math
Y_X(t)\le p_t^2 (d/k)xy/k+t\theta^2r^{44} h .
```

Within one board the old-domain updates are independent. As in [the uniform bound](flow.md), apply Bernstein also to lower deviations of sums of $g(u_a)$ on every rectangle with error $\mu^{1/3}h$ per step. These estimates may be imposed together in the round local lemma. The cumulative loss from load pruning is at most $O(r^{-31})h$ by summing the individual resource bounds over the smaller side. Thus the expected principal loss summed over the rounds through time $t$ is bounded by

```math
(1+o(1))\frac{d}{kD}\frac{xy}{k}
\sum_{j\lt t}\frac{\theta p_j}{f(p_j)}
\le (1+o(1))\frac{d}{kD}\frac{xy}{k}\frac{1-f(p_t)}{b}.
```

The inequality uses the integral from $p_t$ to one. The total error from the pressure recurrence is at most a constant times $T^2\theta^3 r^{44}h/(D p_T)$. Together these give a proposed lower bound

```math
w(X)\ge [1-(1-\delta)(1-f(p_t))]xy/k-o(p_t)h
```

for some fixed $\delta>0$. For matching cuts one should sharpen the final error to the **smaller** side. For highly unequal sides use the analogous one-resource bound from (1) and (3) of [the round estimate](round.md), dividing its potential recurrence by $p_{j+1}$. This gives at least $p_t[1-(1-\delta)(1-f(p_t))-o(1)]$ per resource. Subtract the complementary rectangle by the upper estimate of [the flow argument](flow.md). The fixed surplus is available when $1-p_t$ is bounded away from zero. For early times retain the time factor in the errors, since both $1-f(p_t)$ and the surplus vanish at time zero. In particular all accumulated additive errors above can be bounded by $o(p_t(1-p_t))h$ using the per-step estimates, **except** that the telescoping bound on pruning alone does not provide that time factor. A way to avoid the early-time issue entirely is to replace $f$ throughout by $\sqrt{a^2-2b(1-p)}$ for fixed $\sqrt{2b}<a<1$. The integral then gives $(a-f(p_t))/b$ and the surplus is at least $1-a$ uniformly. With this choice use the resource estimate and complementary rectangle when the smaller side is below $(1-a)m/4$, and the rectangle lower estimate otherwise. Here $m/k=p_t+o(p_t)$ and for a cut with $x+y>m$ the product $xy/m$ is at least $x+y-m$ and at least half the smaller side. These bounds are intended to supply both the flow inequalities and the final Hall slack. The terminal pressure divided by $p_T^2$ is $O(r^{-3})$ at each resource, as required for completion.

Even this proposed argument spends a factor $1/f(p)$ in the exposure integral and requires $2b<1$. It leaves the leading constant one unresolved. No claim of a checked constant-factor theorem or publication is made here.

Cinna Davis directed the work. OpenAI Codex worker 14 and five collaborating Astra agents contributed the source screen, proof drafts, tests of the approaches and synthesis.
