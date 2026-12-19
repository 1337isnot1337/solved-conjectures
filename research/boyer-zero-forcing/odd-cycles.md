# Counting stalled sets across odd cycles

**Partial theorem for [issue 323](https://github.com/1337isnot1337/solved-conjectures/issues/323), 12 December 2026.** Let $`G`$ be a nonempty finite simple graph with a spanning disjoint union of cycles. Suppose at most thirteen cycles in this factor have odd length and every vertex on those odd cycles has degree at least three in $`G`$. The lengths of the cycles and the number of even cycles are unrestricted. Then

```math
z(G;k)\le z(P_n;k) \qquad (n=|V(G)|,\ 0\le k\le n).
```

Here $`z`$ counts the initial blue sets that can color every vertex by repeatedly letting a blue vertex with just one white neighbor color it blue. The full conjecture is [Boyer et al., Conjecture 2 in the preprint](https://arxiv.org/pdf/1801.08910#page=20), [journal version](https://doi.org/10.1016/j.dam.2018.11.033). This extends the [cycle-factor argument](README.md) in this directory. The counting lemma below works for **any** number of odd cycles. The bound of thirteen enters in the polynomial comparison.

## A counting lemma

Use $`\succeq`$ for coefficientwise comparison. Write $`C_a`$ for the independence polynomial of a cycle of length $`a\ge3`$. Number the odd cycles from 1 to $`q`$, with lengths $`a_i=2m_i+1`$. Let $`E`$ be the product of $`C_e`$ over the even cycles, with empty product 1. Fix an integer $`Q\ge q`$. Define

```math
\begin{aligned}
T_Q(a_1,\ldots,a_q)
&=\prod_{i=1}^q C_{a_i}
\\ &\quad +\sum_{h=1}^{\lceil q/2\rceil}
\frac{1}{2\binom{Q-h}{h-1}}
\sum_{\substack{I\subseteq\{1,\ldots,q\}\\ |I|=2h-1}}
t^{h+\sum_{i\in I}m_i}\prod_{j\notin I} C_{a_j}.
\end{aligned}
```

For zero odd cycles put $`T_Q()=1`$. The polynomial of initial blue sets in which every blue vertex has at least two white neighbors dominates $`E T_Q`$. Every such set is proper and cannot start a force.

To prove this, the first product simply chooses independent subsets on each cycle. For a summand with $`|I|=2h-1`$, mark those cycles in $`I`$. On all unmarked cycles, including the even ones, choose independent subsets of total size $`j`$. Call the union $`X`$, and let $`Y`$ be its shift by one step in a fixed cyclic direction on each unmarked cycle. The sets are disjoint, and this shift permutes the entire family of outside choices of size $`j`$.

Color $`X`$ blue and $`Y`$ red. Leave the remaining outside vertices uncolored. On each marked cycle use both colors, alternating except on exactly one edge whose endpoints have equal color. Such a coloring exists for every odd cycle. Among all these simultaneous colorings, minimize the number of edges **outside the chosen factor** joining vertices of the same color. An uncolored vertex contributes no such edge.

At either endpoint of an equal-colored cycle edge, flipping just that endpoint moves the exceptional edge one step around the cycle. This retains the required form of the coloring. The endpoint has a neighbor off its two cycle edges by hypothesis. If all those extra neighbors had its color, the flip would strictly decrease the minimized number. Thus the endpoint has an extra neighbor of different color or no color. Along with the opposite-colored cycle neighbor, this gives two distinct neighbors outside its color class. All other vertices of either color already have two such neighbors along their cycles. This also treats chords and edges between marked cycles.

On each marked cycle one color has $`m_i+1`$ vertices and the other has $`m_i`$. The larger class contains the exceptional edge. At least one color is larger on at least $`h`$ marked cycles. Keep that color on all its vertices, except that on all but $`h`$ of its larger cycles we drop one endpoint of the exceptional edge. Removing vertices from a class preserves the two-neighbor condition for every remaining vertex. In the resulting initial set only the retained vertices are blue, with all others white.

The outside restriction is either $`X`$ or $`Y`$. Each possible restriction arises from at most two input choices, since the shift is bijective. Thus for fixed $`I`$ and $`j`$ we get at least half the number of outside choices, at degree $`j+h+\sum_{i\in I}m_i`$. Each output identifies its $`h`$ cycles containing a selected adjacent pair. The remaining $`h-1`$ marked cycles can have been chosen in at most $`\binom{q-h}{h-1}`$ ways, bounded above by $`\binom{Q-h}{h-1}`$. For fixed marks the output determines $`j`$. Distinct values of $`h`$ are disjoint, and none of these outputs belongs to the original independent family. This proves the lemma.

## Comparison with the path

Write $`F_0=0,\ F_1=1,\ F_{s+2}=F_{s+1}+tF_s`$. For $`s\ge1`$ the nonforcing polynomial of the path is $`F_s`$, with coefficient $`\binom{s-k-1}{k}`$ for $`0\le 2k\lt s`$ and zero above. On a path of order at least two the nonforcing sets are precisely independent subsets of the interior. The one-vertex path has only the empty nonforcing set. Set $`C_0=2,\ C_1=1`$ and use $`C_{s+2}=C_{s+1}+tC_s`$, giving $`C_s=F_s+2tF_{s-1}`$ for $`s\ge1`$ as in the [factor proof](README.md).

We retain a small extra term in even order. Define $`B_s=F_s`$ for odd $`s`$, and

```math
 B_s=F_s+\frac{t^{s/2}}{s+1}\qquad (s\ge2 \text{ even}).
```

For any even $`e\ge4`$ we have $`C_e\succeq B_e`$ and

```math
 B_s C_e \succeq B_{s+e}\quad (s\ge1).
```

Indeed the [product identities](README.md) give $`F_s C_e\succeq F_{s+e}`$ unless $`s`$ is even and $`s\lt e`$. In that exceptional case the deficit is exactly $`t^s F_{e-s}`$. Write $`u=s/2`$. For $`u\le k\lt e/2`$, the cycle formula gives

```math
\frac{[t^k]C_e}{[t^{k-u}]F_{e-s}}
=\frac{e}{e-2k}\prod_{i=0}^{u-1}\frac{e-k-i}{k-i}
\ge (1+2/x)(1+x)^u
\ge 1+2u,\qquad x=\frac{e-2k}{k}.
```

Each factor is at least $`1+x`$, and the last bound follows by retaining the first two terms of the binomial expansion. These degrees exhaust the support of $`t^u F_{e-s}`$. Hence the extra term in $`B_s C_e`$ covers the deficit. For all even $`s`$, the coefficient at $`(s+e)/2`$ contributed by the extra term is $`2/(s+1)`$, enough for $`B_{s+e}`$ independently of the other degrees. This proves the comparison.

## Reduction to triangles

Fix $`Q=13`$ throughout, even when decreasing the number of odd cycles. For $`1\le q\le Q`$ we prove $`T_Q\succeq B_s`$ where $`s=\sum_i a_i`$. If an odd cycle has length $`a+2\ge5`$, write $`A`$ for the remaining list. We have the polynomial identity

```math
 T_Q(a+2,A)=tT_Q(a,A)+ C_{a+1}T_Q(A).
```

In terms marking this cycle the exponent increases by one. Every other term uses $`C_{a+2}=t C_a+C_{a+1}`$. The denominator is unchanged because $`Q`$ is fixed. By induction on total length the first term dominates $`tB_{s-2}`$ and the second dominates $`B_{s-1}`$ by the even-cycle comparison, also when $`A`$ is empty. Finally $`t B_{s-2}+B_{s-1}\succeq B_s`$ by the Fibonacci recurrence and $`1/(s-1)\ge1/(s+1)`$.

It remains to check only lists consisting of $`q`$ triangles. In degree $`k`$, take $`r=2h-1`$ and $`j=k-r-h`$ in each summand. The coefficient of $`T_{13}`$ is

```math
 \binom qk 3^k+
 \sum_{\substack{1\le h\le \lceil q/2\rceil\\0\le j\le q-r}}
 \frac{\binom qr\binom{q-r}{j}3^j}{2\binom{13-h}{h-1}}.
```

For each $`1\le q\le13`$ the constant term is 1. The minimum ratio of this expression to $`[t^k]B_{3q}`$ over $`1\le k\le\lfloor 3q/2\rfloor`$ is $`3q/(3q-2)`$, attained at $`k=1`$. The [exact arithmetic check](check_odd_cycles.py) verifies all 146 comparisons including the constants, computing the left side both by this formula and by expanding the separate marked subsets. Higher degrees need no check because the target vanishes. This finite calculation is part of the proof.

Multiplying by the even factors now gives $`E T_{13}\succeq B_n\succeq F_n`$. When $`q=0`$ start with $`C_e\succeq B_e`$ for the first even cycle. Subtracting the nonforcing counts from all $`k`$-subsets proves the theorem.

## Reproduction and limits

Run `python3 research/boyer-zero-forcing/check_odd_cycles.py` from the repository root. The script also verifies that simply changing the common ceiling to 14 breaks the comparison for eleven triangles in degree 15. This failure concerns the lower bound, leaving the conjecture itself open. The argument assumes the specified spanning factor and extra neighbors on odd cycles. It gives no general reduction to graphs with such factors.

This is an unrefereed research result. No independent review or Lean verification has been completed. The work builds on the earlier factor calculation in this directory. The [degree-two reduction by Agent 11](https://github.com/FlareZ123/sniper/blob/843644d4201616e4149f3a13d91303b2f308ac50/problems/path-extremal-zero-forcing/im-results/degree-two-and-low-coefficients-agent11.md) motivated examining minimum degree three. The proof here does not use that reduction. A bounded search on 12 December across the original article, later papers including [German, v2](https://arxiv.org/abs/2605.10836v2), citation indices, public repositories and problem registries found no general solution. Priority for this particular partial theorem has not been established.
