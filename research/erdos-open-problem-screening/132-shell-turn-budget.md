# Erdős #132: a turning budget for short integer-radius chords

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance occurring at most $n$ times among unordered pairs of every planar set of $n\ge5$ distinct points. This note bounds a portion of the shell–shell budget left open in the [dyadic shell-contact note](132-dyadic-shell-contact-budget.md). It does not require shell points to have lattice pins.

## Integer radii force a gap between distinct rays

Normalize the minimum distance to one. Assume only that all occurring distances at most $T\ge1$ have integral square. Suppose $x,y,z$ are distinct, $s=|xy|$ and $t=|xz|$ are integers at most $T$, and the angle $\alpha$ between the two rays satisfies # Erdős #132: a turning budget for short integer-radius chords

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance occurring at most $n$ times among unordered pairs of every planar set of $n\ge5$ distinct points. This note bounds a portion of the shell–shell budget left open in the [dyadic shell-contact note](132-dyadic-shell-contact-budget.md). It does not require shell points to have lattice pins.

## Integer radii force a gap between distinct rays

Normalize the minimum distance to one. Assume only that all occurring distances at most $T\ge1$ have integral square. Suppose $x,y,z$ are distinct, $s=|xy|$ and $t=|xz|$ are integers at most $T$, and the angle $\alpha$ between the two rays satisfies 0<\alpha\le\pi/3`$`. Then $|yz|\le\max(s,t)\le T`$ by the cosine rule: for $s\le t$, $s^2+t^2-2st\cos\alpha\le t^2+s(s-t)$. Hence $k=s^2+t^2-|yz|^2$ is an integer. Since # Erdős #132: a turning budget for short integer-radius chords

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance occurring at most $n$ times among unordered pairs of every planar set of $n\ge5$ distinct points. This note bounds a portion of the shell–shell budget left open in the [dyadic shell-contact note](132-dyadic-shell-contact-budget.md). It does not require shell points to have lattice pins.

## Integer radii force a gap between distinct rays

Normalize the minimum distance to one. Assume only that all occurring distances at most $T\ge1$ have integral square. Suppose $x,y,z$ are distinct, $s=|xy|$ and $t=|xz|$ are integers at most $T$, and the angle $\alpha$ between the two rays satisfies # Erdős #132: a turning budget for short integer-radius chords

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance occurring at most $n$ times among unordered pairs of every planar set of $n\ge5$ distinct points. This note bounds a portion of the shell–shell budget left open in the [dyadic shell-contact note](132-dyadic-shell-contact-budget.md). It does not require shell points to have lattice pins.

## Integer radii force a gap between distinct rays

Normalize the minimum distance to one. Assume only that all occurring distances at most $T\ge1$ have integral square. Suppose $x,y,z$ are distinct, $s=|xy|$ and $t=|xz|$ are integers at most $T$, and the angle $\alpha$ between the two rays satisfies 0<\alpha\le\pi/3`$. Then $|yz|\le\max(s,t)\le T$ by the cosine rule: for $s\le t$, $s^2+t^2-2st\cos\alpha\le t^2+s(s-t)$. Hence $k=s^2+t^2-|yz|^2$ is an integer. Since k<2st`$ and $2st$ is an integer, we obtain
```math
\frac{\alpha^2}{2}\ \ge\ 1-\cos\alpha
 = \frac{2st-k}{2st}\ \ge\ \frac1{2st}.
```
Thus $\alpha\ge1/\sqrt{st}\ge1/T$. The estimate works for the simultaneous palette of **all** integer radii up to $T$, hence also for a block of dyadic lengths.

## Sum the gap around an entire convex layer

Let $C$ be a strict convex vertex layer of size $h\ge3$. For an oriented boundary arc from $x$ to $y$, let its turn be the sum of exterior angles strictly between its endpoints. Call an unordered pair local if at least one of its two counterclockwise boundary arcs has turn at most $\pi/3$. Both arcs can qualify, in which case counting both is safe. The following estimate bounds the total local pairs having integer lengths up to $T$:
```math
h+2\pi T B,\qquad
B=2+\left(\frac{8\pi}{3}\right)^{1/3}T^{2/3}.
```

For each starting vertex $x$, consider all the forward qualifying arcs to integer-radius neighbors. If there are $d_x\ge1$, let $y_x$ be the furthest such endpoint in counterclockwise order, and let $\Theta_x$ be the turn of that arc. All the associated rays are in the cone of the arc's oriented edge vectors, of width $\Theta_x\le\pi/3$. No two rays coincide because three points of a strict convex layer cannot be collinear. The gap lemma implies $d_x\le1+T\Theta_x$. If $d_x=0$, put $\Theta_x=0$ and use the same upper bound.

Now fix a turning vertex $v$ and charge its exterior angle only to origins $x$ for which $v$ is internal to the arc to $y_x$. If there are any such origins, select the earliest one $x_0$ in the backwards interval before $v$ (the one farthest back, with no full revolution). All charged origins lie on the segment of the boundary arc from $x_0$ to $v$. This segment is contained in the qualifying arc from $x_0$ to $y_{x_0}$. All its chords have length at most $|x_0y_{x_0}|\le T$: adding omitted edge vectors to a chord cannot decrease its length, because the vectors are in a cone of width at most $\pi/3$ and have pairwise nonnegative dot product. Projection on the bisector of this cone bounds the arc length by $2T$.

An open strict convex chain of length at most $2T$, turn at most $\pi/3$, and all squared chord lengths integral has at most $B$ vertices. Indeed for each internal ear with adjacent side lengths $a_i,a_{i+1}$ and turn $\theta_i$, Heron's identity implies its positive area $A_i$ satisfies $4A_i\ge1$. Hence $1\le2a_i a_{i+1}\theta_i$. By Hölder, the number of internal ears is at most $2^{1/3}(2T)^{2/3}(\pi/3)^{1/3}$. Add two endpoints. This is the open-chain form of the [ear budget](132-area-based-lattice-window.md).

Thus each exterior angle is charged at most $B$ times, so $\sum_x\Theta_x\le2\pi B$. Summing the outdegrees proves the estimate, with baseline $h$ charged just once, not at each dyadic scale. One may replace $B$ by the maximum number of actual charged origins or directly use the weighted sum of their counts and the exterior angles. For a layer with at most two vertices the stated numerical bound is trivial.

## What it does and does not bound

Applying the lemma to both layers bounds their **within-layer, bounded-turn** contacts simultaneously. It does not count short chords across opposite sides of the same polygon, nor contacts between the two layers. The latter cannot have an $o(n)$ bound from the integer-square assumption alone, even at unit radius. For $m\ge3$, take $C_i=(4i,i^2)$ and $D_i=(4i,i^2+1)$, for $1\le i\le m$, and add the two points $(4,H),(4m,H)$ for $H=m^2+4$. The lower chain of the first hull consists of the $C_i$ by strict convexity of the parabola. The upper corners complete that hull; all $D_i$ are nonvertices of the first hull, including the endpoints on its vertical sides. The $D_i$ are exactly the second layer. The $m$ vertical unit pairs give a linear contribution, and all squared distances in the entire set are integral. This is not a counterexample to Erdős–Pach. Any sublinear estimate for unrestricted shell–shell pairs has to use additional structure, for example the global restriction on the distance palette in a hypothetical counterexample.

[Clemen–Dumitrescu–Liu](https://arxiv.org/html/2505.04283v5#S2.SS2) and [Aggarwal's convex unit-distance work](https://arxiv.org/abs/1009.2216) concern related layer or convex incidence counts, not this short integer-metric angular condition. The [specialist index](https://erdosproblems.ai/wiki/research/erdos_132) was checked for overlap. This is a partial checkpoint only; the full pre-claim audit has not been completed.

## Regression

The companion `132-shell-turn-budget-check.js` checks the exact integer-angle gap and charged-block diameter on strict hulls of square and triangular subsets, with explicit nonzero fans and paired-shell obstruction models. Run `node 132-shell-turn-budget-check.js` from this directory. It checks the local argument, not finite orders of Erdős #132.
