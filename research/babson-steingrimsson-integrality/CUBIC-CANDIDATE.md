# A candidate obstruction to integrality at cubic mean

**Research draft, 12 December 2026.** This is a proposed extension of
[NSXSHINOBI's construction](PROOF.md) from [PR #1268](https://github.com/1337isnot1337/solved-conjectures/pull/1268).
That proof treats mean degrees at least four. I reuse its marker and restriction
method. The new ingredients are an even-parity table and a way to expose three
different comparisons using the two ends of a single gap.

The target is the same length cutoff in [Babson and Steingrímsson, Remark 6
and Question 7, v1](https://arxiv.org/html/2612.05763v1#Thmtheorem7).
I propose an integer-valued statistic on all permutations with eventual mean
of degree three, a nonnegative half-integral open 23-expression, and no
nonnegative integral open 23-expression. Open patterns prescribe relative
order and some internal adjacencies, with no endpoint constraints.
The draft has no independent review or formal verification. The priority
search was incomplete. It makes no claim about increasing the cutoff,
additional hypotheses, or Mahonian statistics.

## The table

Let $E$ consist of the binary triples 000, 110, 101 and 011. Take $x,z$ in
$E$ and let $y$ range over all binary triples. Set

```math
H(x,z,y)=\tfrac12\sum_{i=1}^3
\big([x_i\ne y_i]+[z_i\ne y_i]\big).
```

This is integral by parity. It cannot have a decomposition

```math
H(x,z,y)=\sum_{i=1}^3\big(A_i(x,y_i)+B_i(z,y_i)\big)
```

into nonnegative integer tables. Indeed, setting $x=z=y$ forces
$A_i(x,x_i)=B_i(x,x_i)=0$ for every even triple. Changing just $y_i$
from zero to one with $z$ fixed shows that
$A_i(x,1)-A_i(x,0)$ depends on $x$ only through $x_i$.
Thus when $x_i=1$, the value $A_i(x,0)$ is a fixed integer $t_i$.
With $z=y=000$ and $x$ of weight two, we obtain

```math
t_1+t_2=t_1+t_3=t_2+t_3=1,
```

which is impossible over the integers.

## Two gaps

Use a marker of 15 low letters in strictly decreasing order with three
increasing thresholds above all lows. In order, its three contiguous blocks are

1. the first twelve lows, the three thresholds, then low 13,
2. low 14,
3. low 15.

Require the first intervening gap to contain at least one unused letter
and the second at least four. Map the four intervals cut out by the
thresholds, from bottom to top, to 000, 110, 101 and 011. Read $x$ from
the first letter of gap one and $z$ from its last, allowing coincidence.

In gap two write $L_i$ for the letter at distance $i$ from the left
boundary and $R_j$ for the letter at distance $j$ from the right boundary,
starting at one. Let $y_i=[L_i>R_{4-i}]$ for $1\le i\le3$.
The two positions compared are distinct and in that order even at length four.

Sum $H$ over eligible marker occurrences to define the statistic $F$.
For each summand in twice $H$, select the corresponding end letter in gap
one and the first $i$ and last $4-i$ letters in gap two. Attach each run
to its adjacent marker block by required adjacencies. Leave an unrestricted
join in each gap, permitting the two sides to touch. Sum over the relative
orders that realize the marker and the specified mismatch. This counts
each qualifying marker once for that summand, since deleting the five
extra letters recovers it and their positions are forced. Each resulting
pattern has length 23 and three blocks. Its mean for $n\ge23$ is
$`\binom{n-20}{3}/23!`$ by distributing the unused positions at the
two ends and two joins. The sum is nonzero by the tests below, hence
the mean has degree three.

## Restricting a proposed integer expression

Use test permutations with two letters in gap one and six in gap two.
Choose all gap letters above all lows. Place the two in gap one in the
intervals specified by $x,z$, increasing if in the same interval.
Put gap two above those letters and the thresholds. Its positions
$i,i+3$ form a pair for each $1\le i\le3$. Give the pairs disjoint
value bands increasing with $i$, ordering each pair according to $y_i$.
Standardize. All table inputs are thereby realized.

Even in subwords, the only decreasing subsequence of length 15 consists
of the lows. A subsequence using any non-low misses the first twelve
lows and can use at most eleven non-lows and three later lows.
Consequently the marker positions are forced, including the three
thresholds between lows 12 and 13. Thus $F$ agrees with $H$ on these tests.

In a nonnegative integral expression with cutoff 23 every positive term
has length 23, since $F$ vanishes on shorter words. Every such term has
at most three blocks, since more blocks give higher mean degree with
positive leading coefficient. Standardize the 23 positions of any
occurrence of this term in a test. The term still occurs on the whole
standardized word, so $F$ there is positive. Marker uniqueness forces
these positions to contain the marker and exactly one and four letters
from the respective gaps.

Both gaps therefore omit positions. Each needs a join without required
adjacency, and there are at most two such joins. Hence the selected
positions in gap two are a prefix of length $s$ and a suffix of length
$4-s$. For $s=0,1,2,3,4$ respectively the only completely selected
pair has index 3, 1, 2, 3, 1. No other comparison among the selected
letters depends on the internal order of any pair. For a fixed selection
the adjacency requirements are independent of the table input. Its
relative order depends only on the chosen one of $x,z$ and the one
visible bit of $y$. Summing these occurrence indicators with their
nonnegative integer coefficients gives exactly the forbidden table
decomposition. This is the proposed obstruction.
