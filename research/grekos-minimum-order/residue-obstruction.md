# Occupied residues of a Sidon three-basis

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/1713>.
OpenAI Codex developed this argument for Cinna Davis's project.

An approach to joining finite constructions is to keep the allowed
residues modulo a large integer fixed while extending the set. There
is a limit to how long a modular Sidon condition can persist.

Let $`A`$ be a set of nonnegative integers and $`R\ge1`$ an integer.
Write $`Y=R^{3/2}`$, $`F=A\cap[0,Y]`$ and
$`B=|F\bmod R|`$. A pair includes the possibility of two equal
summands. A Sidon set has unique unordered pair sums. In the more
general case suppose that the pairs in $`F`$ with a second unordered
representation in $`F`$ form a matching. Thus each element has at most
one partner, possibly itself. Write $`P`$ for the number of elements
of $`F`$ with a partner in $`F`$ in this sense. The matching condition
holds for every prefix of a solution to issue 1713, by the
[partner theorem](https://github.com/1337isnot1337/solved-conjectures/blob/093e361051fc38ad2d11c5cb19ffb64eae0587b9/research/grekos-minimum-order/README.md#triangles-and-arrays).

**Theorem.** Put $`b=(B+P/4)/\sqrt R`$. Uniformly for bounded $`b`$,

```math
\frac{|3A\cap[0,Y]|}{Y}
\le
\frac{b^3+3b^2+3b/2+1/6}{6}+O(R^{-1/2}).
```

In particular, if $`A`$ is Sidon and $`F\bmod R`$ is Sidon in the
cyclic group, this proportion is at most
$`17/18+O(R^{-1/2})`$. Indeed the $`B(B-1)`$ ordered differences
of distinct residues are distinct and nonzero, so
$`B\le\sqrt R+1`$.

If $`3A`$ has asymptotic density one and the matching condition holds
for every prefix, then

```math
\liminf_{R\to\infty}
\frac{B+P/4}{\sqrt R}\ge b_0\gt1.03,
\qquad
b_0^3+3b_0^2+3b_0/2+1/6=6,
```

where $`b_0`$ is the positive root. This follows by monotonicity and
substitution at $`1.03`$. In particular a Sidon basis of order three
must already use more than $`1.03\sqrt R`$ residues by this height
for all sufficiently large $`R`$. For a solution of issue 1713 that
uses a modular Sidon set here, more than $`0.12\sqrt R`$ members of
the prefix must have partners within it, once $`R`$ is large enough.

## Counting the lifts

In each occupied residue $`r`$ let $`a_r`$ be the smallest element
of $`F`$ there. Every other member $`x`$ in that residue gives a
positive integer $`j=(x-a_r)/R`$. We claim that at most $`P/4`$
indices $`j`$ repeat, and none occurs three times.

Indeed, two occurrences in different residues give

```math
x-a_r=z-a_s,\qquad x+a_s=z+a_r.
```

All four endpoints are distinct. Both pairs in the second equality
are partners. A third occurrence would give $`x`$ two partners.
Also a least element $`a_r`$ used here cannot occur in any other
such equality, since its partner $`z`$ determines the residue $`s`$
and then the index $`j`$. Each nonleast element has just one index
and is never a least element. Hence distinct repeated indices use
disjoint sets of four partnered elements. This proves the claim.

Consequently, simultaneously for all $`0\le y\le Y`$,

```math
|A\cap[0,y]|\le B+P/4+y/R.
```

## Counting sums below the cutoff

Write $`C=B+P/4`$. On $`[0,Y]`$ the counting measure of $`F`$
assigns to every initial interval at most the mass assigned by
$`\nu=C\delta_0+R^{-1}\,dx`$. For triples in the region
$`x_1+x_2+x_3\le Y`$, fix any two variables. The section in the
other variable is empty or an initial interval. Replacing the
counting measure by $`\nu`$ in each variable successively therefore
gives an upper bound on the number of ordered triples. Integrating
over the corresponding simplices gives

```math
C^3+3C^2Y/R+3CY^2/(2R^2)+Y^3/(6R^3).
```

Each sum with a representation by three distinct elements accounts
for at least six ordered triples. At most $`|F|^2`$ sums use only
representations with a repeated summand, since each is of the form
$`2x+z`$. For bounded $`b`$ this error is $`O(R)`$. Dividing the
ordered bound by six and adding the error proves the theorem.

This argument leaves open whether an unrestricted set can have
cofinite triple sums and remain minimal at order four. In particular
there is no assumption in the question that the occupied residues
are Sidon at any scale.

## Review

A second Codex session independently checked this written argument
on 27 December 2026, taking the partner theorem as an input. It
checked the disjointness of repeated indices, the measure comparison
and the stated constants. The review did not assess priority. There
is no formal verification.
