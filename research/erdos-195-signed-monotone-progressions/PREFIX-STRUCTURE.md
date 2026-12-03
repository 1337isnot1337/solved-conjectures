# Prefix constraints for the signed four-term problem

The unrestricted question in [Erdős #195](https://www.erdosproblems.com/195)
and [repository issue #810](https://github.com/1337isnot1337/solved-conjectures/issues/810)
remains open. [Adenwalla's Question 1](https://arxiv.org/html/2211.04451v7#S6)
asks for the signed one-sided enumeration, and [Kohlmeyer–Kruer](https://hexagonmath.org/2611.00785v1)
provide their four-term avoidance on the nonnegative domain.
[Thompson, Section 2](https://arxiv.org/abs/2609.13350) gives the raw
precedences and closure condition used below. The propagation rules
and the acyclic obstruction concern continuations beyond that condition.

## Prefix precedences and the one-anchor rules

Write $`\prec`$ for index order. In a prospective continuation of a finite
prefix $`P`$, write $`x\to y`$ when the unlisted integer $`x`$ must precede the
unlisted integer $`y`$. For every pair $`a\prec b`$ already in the prefix, form
$`c=2b-a`$ and $`d=3b-2a`$. If both are unlisted, the edge $`d\to c`$ is mandatory.
An already ordered triple $`a\prec b\prec c`$ requires $`d`$ to occur before
$`c`$ in the prefix. Call this latter condition closure.

Transitivity is valid, and the first endpoint of an arithmetic progression
can force the following two additional rules. For a mandatory $`x\to y`$,
if $`a=2x-y`$ is listed, the progression $`(a,x,y,2y-x)`$ requires $`2y-x`$ to
precede $`y`$. If $`a=3x-2y`$ is listed, the progression $`(a,2x-y,x,y)`$
requires $`x`$ to precede $`2x-y`$. Keep these as new tail edges when their
endpoints are unlisted. In the second rule an already listed middle
term $`2x-y`$ instead certifies the obstruction immediately. A self-loop in the transitive closure certifies
that the prefix cannot start an avoiding permutation.

These rules are stronger than acyclicity of the raw edges. Take
$`P=(0,1,11,8,9)`$. Its ordered pairs impose exactly

```math
(3,2),(2,5),(5,7),(22,15),(24,16),(25,17),(27,18),(31,21),(33,22).
```

The ten old pairs contribute nine raw edges because the progression
starting $`(8,9)`$ has third term $`10`$ and fourth term $`11`$, which
is already listed. There is
no ordered three-term progression in the prefix. The raw edges are
acyclic, but their chain $`3\prec2\prec5\prec7`$ forces $`(1,3,5,7)`$
in order. The first additional rule supplies $`7\to5`$ from $`3\to5`$,
contradicting $`5\to7`$.

For any nonempty prefix the saturation by these two rules and transitivity
stays finite. Let $`I=[m,M]`$ be the range between the least and greatest
listed integers. A raw edge has nonincreasing distance to $`I`$ and cannot
change between the two external rays. This property is preserved by
transitivity, with an edge from inside $`I`$ necessarily staying inside.
If the source $`x`$ of an edge $`x\to y`$ is outside $`I`$, then neither
$`2x-y`$ nor $`3x-2y`$ can be in $`I`$. If $`x\in I`$, the first rule compares
the values $`a+3(x-a)`$ and $`a+2(x-a)`$ in that order, and their positions
relative to $`I`$ preserve the property. The second rule then compares
$`x\in I`$ with $`(x+a)/2\in I`$. All endpoints throughout are in
$`[3m-2M,3M-2m]`$, as are those of the raw edges.

If the support equals the entire interval $`I\cap\mathbb Z`$, a raw edge
stays on an external ray and its source has at least twice the distance
from $`I`$ that its target has. Indeed, on the upper ray the common
difference $`h>0`$ obeys $`c-h\le M`$, so
$`d-M=(c-M)+h\ge2(c-M)`$. The lower ray follows by reflection. This
stronger ratio is preserved by transitivity. The one-anchor rules have
no source in $`I`$ on this support. A progression of four unlisted values
on a single ray has at most one adjacent pair with that distance ratio.
The same holds on the three-term portion of a progression split one
against three between the rays. In a two-against-two split, the only two
same-ray comparisons go in opposite numerical directions. Hence a rule
that uses two same-direction mandatory adjacent comparisons in an
entirely unlisted progression cannot add a tail edge on this support.

## Rigidity of three-term-free orders and outward shells

In any three-term-free order on an integer interval, comparisons along
each fixed-step sequence must alternate. In particular, one parity
precedes the other across every pair of numerically adjacent values.
Suppose an exception has odd difference $`d`$ as small as possible. Then
$`d\ge3`$. If the nonpreferred endpoint can be reflected about the
preferred endpoint within the interval, translate and reflect the
coordinates to name them $`0,d,2d`$ with $`0,2d`$ in the nonpreferred
parity. The exception is $`0\prec d`$, so alternation along step $`d`$
gives $`2d\prec d`$. The smaller odd gaps $`d-2`$ give
$`d\prec2`$ and $`d\prec 2d-2`$. Hence $`0\prec2`$ and
$`2d\prec2d-2`$. These conflict with alternation along step $`2`$ because
$`d`$ is odd and the comparisons between $`(0,2)`$ and $`(2d-2,2d)`$
must have the same numerical orientation. If the reflection is instead
about the nonpreferred endpoint, reverse the total order to switch the
preferred parity and apply the same argument.

On all integers a reflection is always available. The resulting parity
separation on every residue class is the integer case of Hirose–Saito’s
binary-map classification. The finite interval estimate is what the
shell argument below uses. [Hirose–Saito, Lemmas 2.4–2.5 and Proposition 2.6](https://doi.org/10.1007/s11083-024-09677-7)

On an interval of span $`L`$, at least one reflection lies in the interval
if $`3d\le L`$, since the
two reflection points and the exception endpoints span $`3d`$. Therefore
all opposite-parity pairs with gap at most $`L/3`$ respect the adjacent
parity preference. Any exception at distance at most $`L/3`$ would give a smallest
exception within the same bound.

To extend the [binary-shell obstruction](README.md#1-contiguous-outward-shells-do-not-suffice),
let $`0=T_0\lt T_1\lt\cdots`$ be integer boundaries tending to infinity.
Append the shell $`T_i\le |x|\lt T_{i+1}`$ at step $`i`$. Assume that the
positive restriction of each internal shell order avoids monotone
three-term progressions. Let $`V`$ be the first boundary strictly greater than one.
Take a boundary $`T\ge\max(200,2V)`$ and let $`U`$ be the first boundary at least $`T+12`$.
If $`U\le11T/4`$, choose an odd integer $`h`$ strictly between

```math
\max(T/2,U/3)\qquad\text{and}\qquad\min(T-1,(U-1)/2).
```

This interval has length greater than two. The lower bound
$`U\ge T+12`$ gives $`(U-1)/2-T/2\ge 11/2`$, and the upper bound
$`U\le 11T/4`$ gives $`T-1-U/3\ge T/12-1`$. The other two differences
are $`T/2-1`$ and $`U/6-1/2`$. Then $`(0,h,2h,3h)`$ occupies
successively later shells.
Otherwise let $`S`$ be the boundary immediately preceding $`U`$, so
$`T\le S\le T+11`$. Take odd $`h`$ with $`S/2\lt h\le S/2+2`$. Both pairs
$`(2h,3h)`$ and $`(2h+1,3h+1)`$ belong to the positive part of the shell
$`[S,U-1]`$. The bound $`3h\le3T/2+45/2\lt7T/4-12\lt U-1-S`$
makes their common gap at most one third of its span. Their first elements have opposite parities, so
one pair is ordered increasingly by the interval result. In $`(0,h,2h,3h)`$
or $`(1,h+1,2h+1,3h+1)`$ as appropriate, both initial terms already
precede this pair and each other. This yields a monotone four-term
progression. The argument also applies to nonnegative shells.

The obstruction assumes internally three-term-free positive shells. The
prefix rules are necessary conditions for a continuation, and the example
shows that these conditions extend beyond raw acyclicity. The existence
of a general signed avoiding permutation remains unresolved.
