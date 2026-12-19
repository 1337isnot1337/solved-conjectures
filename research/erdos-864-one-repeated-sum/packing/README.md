# Exact integer carries from almost complete differences

[Issue 1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120) · [Proof](proof.md) · [Checks and sources](audit.md) · [Previous bounded-exception result](../bounded-exceptions.md)

**Partial theorem toward [Erdős 864](https://www.erdosproblems.com/864), 12 December 2026.** The original question concerns a set of integers in $`[1,N]`$ with at most one multiply represented unordered sum. Equal summands count. The proposed upper bound is $`(2/\sqrt3+o(1))\sqrt N`$. We give an obstruction to attaining the larger bound $`(\sqrt2+o(1))\sqrt N`$. The obstruction has a quantitative form for arbitrary integer Sidon sets, and a stronger conclusion for full lifts from cyclic Sidon sets.

## A lower bound that holds at every central shift

Let $`B\subset\{0,\ldots,m-1\}`$ be an **integer** Sidon set. Thus all its unordered sums are distinct, diagonals included. Write $`k=|B|`$ and assume $`k\sim\sqrt m`$. Count ordered representations, with repetitions allowed, by

```math
 R(s)=\#\{(x,y,z,w)\in B^4:x+y+z-w=s\}.
```

Let $`W`$ count the nonzero residues with **two** representations as an ordered difference of marks modulo $`m`$. There can be no more than two. Equivalently, $`W`$ counts the ordered quadruples in $`B^4`$ with $`x+y-z-w=m`$. Define

```math
 h(v)=(1/4-|v|)_+,\qquad J(v)=\int_0^1 h(v-u)\,du.
```

**Theorem.** Uniformly for every integer $`s`$,

```math
 R(s)\ \ge\ m\max\{J(s/m),J(2-s/m)\}-\frac{25}{2}W-o(m).
 \tag{1}
```

In particular, if the differences of $`B`$ cover all but $`o(m)`$ residues modulo $`m`$, then $`W=o(m)`$ and

```math
 R(s)\ge (1/32-o(1))m\qquad(0\le s\le 2(m-1)).
```

For each fixed $`\delta>0`$ there are $`\gg_\delta m`$ representations throughout $`[-(1/4-\delta)m,(9/4-\delta)m]`$ whenever this interval is nonempty. These statements apply to the ordinary representatives of **any** cyclic Sidon set of asymptotically maximum size. They continue to apply after deleting $`o(\sqrt m)`$ arbitrary marks.

The [earlier theorem](../bounded-exceptions.md) gives a more precise law on a longer range for general near-maximum integer Sidon sets, with a bounded number of possible exceptional shifts. Here we remove even a single exception on the indicated range under a difference-cover hypothesis. No distribution law for the integer carries is assumed.

## A constraint on every near-extremizer of the weaker bound

Suppose $`A\subset[1,N]`$ satisfies the one-exception condition and $`|A|\sim\sqrt{2N}`$. By the [short-difference estimate](../short-differences.md), all but $`o(\sqrt N)`$ marks are paired by reflection about $`S/2`$, with $`S=N+o(N)`$ the exceptional sum. Write the positive distances of the paired marks above the center as $`b+\eta`$, with $`\eta=0`$ for even $`S`$ and $`\eta=1/2`$ for odd $`S`$. Ignore a possible mark at the center. The corresponding integers $`b`$ form a Sidon set $`B`$, since two marks above the center have sum strictly larger than $`S`$.

Choose **any** $`m\sim N/2`$ with $`m>\max B`$. Then $`|B|\sim\sqrt m`$, and

```math
 W\ \ge\ (1/400-o(1))m.
 \tag{2}
```

Indeed, $`R(-2\eta)=0`$. A solution would give the same sum of offsets from the center for the two positive distances $`x+\eta,y+\eta`$ and the mixed pair $`w+\eta,-z-\eta`$. This sum is positive and the unordered pairs are different. Now $`J(-2\eta/m)=1/32+o(1)`$, proving (2). The same conclusion holds for moduli just below the span by discarding the $`o(\sqrt m)`$ marks outside the interval first, using the ordinary Sidon bound on the discarded interval.

## Two full reflected blocks

Suppose instead that $`k\sim\sqrt m`$, $`W=o(m)`$, $`s>2\max B`$ and $`A=B\cup(s-B)`$ has only one repeated unordered sum. Then

```math
 s\ge (9/4-o(1))m,\qquad
 |A|\le (4/3+o(1))\sqrt N
```

whenever $`A`$ fits in an interval of $`N`$ consecutive integers. In fact a solution counted by $`R(s)`$ gives $`x+y=(s-z)+w`$, a second collision below $`s`$. Thus (1) forces the lower bound on $`s`$. The [interval discrepancy estimate](proof.md#summing-the-rows) gives $`\min B=o(m)`$, so the diameter is $`s-2\min B\ge(9/4-o(1))m`$.

For a general integer Sidon set, $`W`$ can be of order $`m`$. Also, the two-block obstruction leaves a gap from $`4/3`$ to $`2/\sqrt3`$ even under its extra hypotheses. This does not resolve the unrestricted conjecture.
