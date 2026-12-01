# A lower bound from side lengths on coordinate lines

Consider a finite dissection of a cube of integer side $L$ in dimension $d\ge2$, with tile side lengths $s_i$ all integers. The scale is free. Dehn's rationality theorem lets one choose such a scale for any homothetic dissection. All line arguments below ignore the finitely many coordinate hyperplanes that support tile faces. [Dehn's theorem, recalled by Frankl, Meir and Pach](https://math.nyu.edu/~pach/publications/cubes111115.pdf)

Fix a prime $p$. Call the tiles with $p\nmid s_i$ the set $I$, and let $U$ be their union. Assume $I$ is nonempty.

**Theorem.** Assign a nonnegative weight $w_r$ to each nonzero side residue that occurs. Suppose every nonempty list of occurring residues summing to $L$ modulo $p$, allowing repetitions, has total weight at least one. Then

```math
 \sum_{i\in I} w_{s_i\bmod p}^{\,d}\ \ge\ 1.
```

Indeed, on any coordinate line meeting the interior of $U$, the nonzero residues of the intersected tiles have sum $L$ modulo $p$. Integrate their weights over the projection perpendicular to coordinate $j$. Each cubical tile has projection of measure $s_i^{d-1}$, whence

```math
 |\pi_j U|\le\sum_{i\in I} w_{s_i\bmod p}\,s_i^{d-1}.
```

Loomis–Whitney gives $|U|^{d-1}\le\prod_j|\pi_jU|$. Apply Hölder to the sum on the right and use $|U|=\sum_{i\in I}s_i^d$. Cancelling the common positive factor proves the inequality. The same argument only needs the weight hypothesis on lists actually occurring along lines.

**One residue.** If $p\mid L$ and every tile in $I$ has the same residue, each line meeting $U$ meets at least $p$ such tiles. Taking weight $1/p$ proves that there are at least $p^d$ tiles in $I$. Equality forces all these tiles to have the same physical side length by equality in Hölder, and almost every coordinate line through $U$ meets exactly $p$ of them by equality in the projection bounds. Dividing a cube of side $p$ into unit cubes attains equality. In dimension $d=p-1$ the bound $p^d$ already exceeds $d^d$. Thus at any integer scale with $p\mid L$ and $I$ nonempty, a tiling at or below $d^d$ must use at least two different nonzero side residues.

If $p\nmid L$ and the unique nonzero tile residue is $r$, the same proof gives at least $t^d$ such tiles, where $t$ is the least positive representative of $L/r$ modulo $p$.

**Several residues.** Let $[x]_p$ denote the representative between zero and $p-1$. If $p\mid L$, then for every nonzero multiplier $a$,

```math
 \sum_{i\in I} [a s_i]_p^d\ge p^d.
```

The sum of the positive representatives along each nonempty trace is a positive multiple of $p$. This gives the weights in the theorem. When $p\nmid L$ the analogous lower bound is $[aL]_p^d$. The least possible length of a nonempty list of the occurring residues with sum $L$ also gives an unweighted bound, by using its reciprocal as every weight.

**Exceptions have a projection cost.** Assume $p\mid L$. Let $J$ be the tiles in one nonzero residue class and $K=I\setminus J$. Let $V$ be the union of $J$, with positive volume. A line through $V$ either meets some tile of $K$ or meets at least $p$ tiles of $J$. Consequently

```math
 \sum_{i\in K}s_i^{d-1}
 \ \ge\ |V|^{(d-1)/d}\left(1-\frac{|J|^{1/d}}p\right).
```

To see this, bound every projection of $V$ by the sum on the left plus $p^{-1}\sum_{i\in J}s_i^{d-1}$, apply Loomis–Whitney, and use Hölder on the last sum. In a tiling with at most $(p-1)^d$ pieces the right side is at least $|V|^{(d-1)/d}/p$.

These restrictions apply to genuine cube tilings without any recursive subdivision hypothesis. Two opposite nonzero residues can already cancel on a two-tile trace. The projection argument alone then allows exponentially fewer than $d^d$ tiles.
