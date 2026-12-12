# How many variable links are needed?

Working note for [Erdős 64, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661402385),
eg18, 12 December 2026. Author checks only. No Lean or priority claim.

The [variable-link proof](MIXED-CYCLE-LINKS.md) uses about
$`\log_2\log m`$ independently chosen links to get a linear number of
different lengths from $`m`$ choices per link. Could a constant
number already suffice by taking both arc choices, crossing a
matching three times or using two disjoint passages?

We give three obstructions.

1. For $`r`$ independent pairs of rims with $`m`$ links apiece and
   one crossing of each matching, the exponent
   $`1-2^{-r}`$ in the lower bound on the number of different totals
   is best possible. The examples have fixed entrance and exit.
   All four arc choices per link are allowed.
2. Even in fully matched cubic graphs with many comparable rims,
   large power-of-two cycles can require more than two crossings
   of some matching. We give examples on **any prescribed** loopless
   support with $`r`$ edges and no isolated vertices. Along a sequence
   of examples, $`r=(1-o(1))\log_2\log_2 m`$.
3. For each fixed $`r`$ there is a $`\delta_r\gt0`$ and there are
   arbitrarily large pairs of $`m`$-cycles with a perfect matching
   between them in which cycles using at most $`r`$ matching edges
   have at most $`m^{1-\delta_r}`$ different lengths. No such
   cycle of length at least $`m^{1-\delta_r}`$ is dyadic.
   This statement permits arbitrary orders of traversal and repeated
   crossings of the **same** matching.

The simplest examples have squares. In [a separate step](#forcing-large-girth)
we preserve both cubic obstructions with girth at least
$`(1-\eta)\log_2 m-O(1)`$ for any fixed $`0\lt\eta\lt1`$.
In the last assertion every cycle with at most $`r`$ crossings
can be required to have length at least
$`\Omega(m^{(1-\eta)/r})`$. We can still take a fixed positive
$`\delta`$ depending on $`r,\eta`$. Intermediate lengths and
larger numbers of crossings remain. These are obstructions to
particular methods, and Erdős–Gyárfás stays open.

## Cancelling one common digit

Let $`D`$ be a power of two, $`D\ge 128r`$, and put
$`m=gD^n`$, where $`g=3\cdot2^\nu`$ with $`\nu\ge0`$ integral.
Initially $`g=3`$. Use positions $`0,\ldots,m-1`$ with expansions

```math
                  x=z+g\sum_{j=0}^{n-1}x_jD^j,\qquad
                  0\le z\lt g,\quad 0\le x_j\lt D .
```

Permute these positions by either keeping
$`x_j`$ or replacing it by $`D-1-x_j`$. We call the corresponding
sign $`+1`$ or $`-1`$. A sign may depend on higher input digits
only. Leave $`z`$ alone for now. Later, for each full string
of higher digits, we may use any permutation of its $`g`$ values.
Thus the output $`y`$ determines the input successively
from the most significant digit. Every input prefix class maps to
an output prefix class, and both are intervals in their respective
linear orders.

Consider an integer length

```math
          \ell=c+wm+\sum_{i=1}^{s}(\epsilon_i x_i'+\tau_i y_i'),
          \quad |c|\le 4r,\quad s\le 2r,\quad
          \epsilon_i,\tau_i\in\{-1,1\},
```

where the primes label paired positions, possibly from different
permutations. Write $`\sigma_{ij}`$ for the sign at digit $`j`$ of
the $`i`$-th pair. Call that digit cancelled if

```math
            \sum_i(\epsilon_i+\tau_i\sigma_{ij})x_{ij}'=0,
```

where $`x_{ij}'`$ denotes the digit itself. This permits cancellations
in groups. Put $`W=gD^j`$. Modulo $`DW`$ the terms from higher
digits and $`wm`$ vanish. The reflected digits at $`j`$ contribute
in addition an integer multiple of $`(D-1)W`$ with multiplier at
most $`s`$ in absolute value. Lower parts of the $`2s`$ positions
each cost less than $`W`$. Hence

```math
                  \mathrm{dist}(\ell,DW\mathbb Z)
                    \le 4r+3sW\le 10rW.
```

In particular the digit at $`j`$ of $`\ell\bmod m`$ is in a
fixed set of at most $`22r`$ values, regardless of signs, lower
digits, or carries. Each specified cancelled digit costs a factor
at most $`22r/D`$ in counting possible residues modulo $`m`$.
For several specified digits multiply the factors since we count
all strings obeying the digit restrictions.

Also $`\ell`$ cannot be a power of two at least $`2^\nu D^{j+1}`$.
Indeed such a power is a multiple of $`2^\nu D^{j+1}`$ and is prime to
three, so its distance to $`DW\mathbb Z`$ is exactly $`DW/3`$.
This is the reason for the factor three in $`g`$.
Take $`g=3`$ up to the large-girth extension.

## One crossing of each matching

Take $`r`$ disjoint pairs of cycles of length $`m+1`$, with one
terminal on each cycle at position $`m`$. Within a pair, match the
remaining $`m`$ positions one to one. For pair $`i`$ let $`V_i`$
be the lengths of simple paths between its terminals using a single
matching edge. Once the matched positions $`x,y`$ are chosen, the
lengths are

```math
                1+\{x+1,m-x\}+\{y+1,m-y\}.
```

The lower bound valid for every matching is

```math
                 |V_1+\cdots+V_r|\ge m^{1-2^{-r}} .
```

Indeed switching the first arc gives the $`m`$ distinct signed
differences $`2x+1-m`$. For any finite nonempty $`S`$, choosing
one representation $`v-w`$ for each difference gives an injection
$`(a,v-w)\mapsto(a+v,a+w)`$ from $`S\times(V_i-V_i)`$ to the
Cartesian product of $`S+V_i`$ with itself. Start with a singleton
and iterate.

For the converse take $`n=2^r`$. Index the digit positions by all
sign vectors of length $`r`$. At each digit use the corresponding
entry for the matching of pair $`i`$. Given **any** path choices,
the total has the form above with $`s=r`$ and $`r\le c\le3r`$.
One common digit has signs $`-\epsilon_i\tau_i`$ for every $`i`$.
All its coefficients vanish. Counting the union over digits, and
using the range from zero to $`r(2m+1)`$, gives

```math
      |V_1+\cdots+V_r|\le (3r+1)n(22r/D)m
                        \le 300r^2\,2^r\,m^{1-2^{-r}} .
```

Thus the exponent is sharp for each fixed $`r`$, along unbounded
$`m`$. If desired, subdivide **every** edge of the example into
three edges. The same cardinality statements hold and all cycles
then have length divisible by three. That variant has degree-two
vertices and one third or less of the vertices of each rim matched.

For a growing $`r`$ take $`D=2^{2r+7}`$. The displayed count is
$`o(m)`$, and
$`r=\log_2\log_2 m-O(\log\log\log m)`$.
Consequently the number of one-link choices used for the linear
seed in the variable-link proof is asymptotically necessary in this
model. It is possible that adaptive choices of other links in the
host give more than these fixed-terminal sums.

## Two passages on an arbitrary support

Let $`F`$ be a finite loopless multigraph with $`r`$ edges and
no isolated vertices. Replace each vertex of degree $`d`$ by a rim
of length $`dm`$ with one consecutive block of $`m`$ positions per
incident edge. Match the two blocks for each edge using its own
row of the preceding array of $`2^r`$ sign vectors. This is a
simple cubic graph, even if $`F`$ has parallel edges. Rims are
comparable if the degrees are comparable.

For a simple cycle using at least one matching edge, the rim arcs
at any one rim pair successive selected contacts in cyclic order.
Each contact occurs exactly once. Writing each arc as the difference
of its endpoint coordinates plus a possible whole rim length, the
endpoint signs alternate in cyclic order. In particular, if the cycle
uses two edges in a given matching, the two signs on its first
block are opposite, and those on its second block are opposite too.
The products $`\epsilon_i\tau_i`$ therefore agree on those two
edges, regardless of their order in the matching.

If at most two edges per matching are used, one sign vector again
cancels a digit, since it has only one requirement per matching.
Block offsets are multiples of $`m`$, and $`c=s\le2r`$ counts
the matching edges. Thus there is no dyadic length at least
$`m/3`$ in this class of cycles. The number of different lengths
is at most $`(2r+1)n(22r/D)m+r`$, counting also the rims, which
are divisible by three. The same growing choice of $`r,D`$ as
before makes this $`o(m)`$.

This applies in particular to the path support and the two passages
across it. Even when all interior sites are covered, a proof using
only two links per cut cannot always target a large dyadic.
The [ordered positive result](ORDERED-RIM-LINKS.md) uses the absence
of small dyadics and also allows four links across a cut.


## Many crossings of one matching

We now allow up to $`r`$ crossings in just one pair of rims.
Even four crossings can give different products of endpoint
signs in one matching. A common permutation independent of all
prefixes would then have no digit cancelling all four terms
separately. We instead cancel sums on intervals of positions.

Put $`b=\lceil\log_2(128r)\rceil`$, $`D=2^b`$ and choose a top
prefix of $`t\ge1`$ unchanged digits. Append $`r`$ successive
blocks of digits in descending significance. At step $`h`$, if
$`A`$ digits have already been specified, append

```math
                   q_h=2^{h+4}h(bA+2)
```

more digits. Let $`n`$ be the final number, still using the extra
low digit of size three. The permutation will have a separate
sign sequence of length $`q_h`$ for each of the $`D^A`$ input
prefixes at step $`h`$.

**Choice of signs.** We use a binary covering array with repeated
coverage. For every choice of at most $`h`$ different prefixes and
any desired signs on them, at least $`q_h/2^{h+1}`$ of the columns
should realize the assignment. Independent fair signs suffice for
existence. There are at most $`(1+2D^A)^h\le\exp(h(bA+2))`$
assignments. For a fixed assignment the number $`X`$ of successful
columns has binomial law with $`q_h`$ trials and probability
$`p\ge2^{-h}`$. Applying Markov's inequality to $`\exp(-X)`$
gives

```math
 \Pr[X\lt q_hp/2]
 \le \exp(q_hp/2)(1-p+p/e)^{q_h}
 \le \exp(-q_hp/8)
 \le \exp(-2h(bA+2)).
```

The union bound gives the required array for each step. Fix those
arrays once, independently of the cycles being tested.

**Finding a step with no split.** Consider the selected matching
edges of any simple cycle using between one and $`r`$ of them.
Call an input prefix active if it contains a selected position.
There is some step $`h`$ that starts with at most $`h`$ active
prefixes and during which none of them splits into two or more
active prefixes. Otherwise, inductively, the number after step
$`h`$ would be at least $`h+1`$. It starts at one or more before
the first step. At step $`h`$, if it is exactly $`h`$ it must
increase, and if it is larger it cannot decrease. After step $`r`$
there would be too many selected positions.

For this step all selected positions inside any one active prefix
have **identical digits throughout the step**. Their images lie in
one output prefix interval and no other selected positions map into
it. Thus for this prefix $`P`$ the sums

```math
           e_P=\sum_{i\in P}\epsilon_i,\qquad
           f_P=\sum_{i\in P}\tau_i
```

are both zero if the number selected there is even, and both in
$`\{-1,1\}`$ otherwise. This follows from alternation on each of
the two rim intervals. Prescribe sign $`-e_P f_P`$ for each odd
prefix. At each column realizing this assignment the entire input
digit coefficient cancels, prefix by prefix. This remains true
if all active prefixes are even.

This argument also applies to paths between the two fixed
terminals in the $`m+1`$ model. At a terminal insert its coordinate
$`m`$ in the alternating sequence on that rim, outside all the
prefix intervals. Its signed contribution vanishes modulo $`m`$.
There is at most one wrap term of $`m+1`$ per rim, so
$`|c|\le r+2`$ in the representation above.

**Counting.** At a given step and for a fixed assignment the
cancelled digits include a fixed set of
$`q_h/2^{h+1}=8h(bA+2)`$ positions. The positions may be identified
from the signs alone. The number of possible residues of lengths
using this step, over all its assignments, is at most

```math
         m\exp(h(bA+2))(22r/D)^{8h(bA+2)}
            \le m\,2^{-bt}.
```

Here $`22r/D\lt1/4`$ and $`A\ge t`$. In either model the possible
lengths lie between zero and $`2m+2`$. Including the pure rims for
the cycle model gives at most $`3rmD^{-t}+1`$ lengths in each
model. Every cancelled digit used above has $`j\lt n-t`$, so every
dyadic at least $`D^{n-t}`$ is excluded. The two pure rims in
the cycle model have length $`m`$, divisible by three. They can
be ignored in this exclusion.

To express this in terms of $`m`$ set

```math
           C_r=\prod_{h=1}^r(1+2^{h+4}h(b+2)),
           \qquad \delta_r=1/(2C_r).
```

The recursion gives $`n\le C_rt`$, hence
$`m^{\delta_r}\le\sqrt{3}D^{t/2}`$. For large $`t`$ both
$`3rmD^{-t}+1`$ and $`D^{n-t}`$ are at most
$`m^{1-\delta_r}`$, proving the third assertion. Even with
$`t=r`$ and growing $`r`$ the number of attainable lengths is
$`o(m)`$. Since $`n\ge t\,2^{r(r+1)/2}`$ and
$`\log_2 C_r=r(r+1)/2+O(r\log(r+1))`$, this gives examples with

```math
                  r=(\sqrt{2}+o(1))\sqrt{\log_2\log_2 m}.
```

The same cancellation argument covers disjoint rim arc systems
with alternating endpoints, whether or not they close to just one
cycle. It does not control paths with additional free endpoints
inside the active intervals.


## Forcing large girth

Here is a local switching argument that keeps all coarse digit
choices intact. Take either cubic construction. Fix the matching
between intervals of $`g`$ sites given by the higher digits.
Between each two paired intervals we are free to permute their
$`g`$ direct matching edges. Call all these edges links. Assume
$`g`$ is sufficiently large. For any positive integer $`u`$ we
can simultaneously require

* girth at least $`T=\lfloor\log_2 g\rfloor-5`$,
* length at least $`H=\lfloor g^{1/u}/32\rfloor`$ for every
  simple cycle using at most $`u`$ links.

Call cycles violating either requirement bad. Choose the
permutations to minimize lexicographically the numbers of bad
cycles in order of increasing length. If any remain, let $`C`$
be one of shortest length $`l`$. It contains a link $`xy`$
since all rim lengths are at least $`g`$. Find another link
$`x'y'`$ in the same pair of intervals, with $`x,x'`$ on the
same side, as follows. From either $`x`$ or $`y`$ exclude
vertices reachable

1. in fewer than $`T`$ edges, or
2. in fewer than $`H`$ edges using at most $`u-1`$ links.

From a fixed endpoint the first set has size at most $`3\cdot2^T`$
by maximum degree three. When $`H\ge1`$, the second has size
at most

```math
            \sum_{i=0}^{u-1}(2H+1)^{i+1}\le 2(3H)^u .
```

Indeed the $`i+1`$ signed rim distances between and around the
$`i`$ links determine the entire sequence of link choices.
At a site there is only one link. For $`H=0`$ the second
set is empty. Across both endpoints at most
$`6\cdot2^T+4(3H)^u\lt g`$ vertices are excluded. Hence
some link in this same pair has both ends available.

Replace $`xy,x'y'`$ by $`xy',x'y`$. A new bad cycle of length at
most $`l`$ using only one new edge would give an old path of one
of the two excluded types. If it uses both new edges, removing
them gives two paths. A path from $`\{x,y\}`$ to $`\{x',y'\}`$
is again excluded. Otherwise closing each path with its original
link makes a simple cycle strictly shorter than the new one.
If the new length violates the girth bound, both old cycles
violate it too. If it violates the second bound, each old cycle
has at most $`u`$ links and length below $`H`$. Either way
there was a bad cycle shorter than $`l`$, impossible. Thus no
new bad cycle of length at most $`l`$ is created and $`C`$ is
destroyed, contrary to minimality.

For any fixed integer $`R\ge2`$ use this freedom with

```math
                    g=3D^{(R-1)n},\qquad m=3D^{Rn}.
```

Then $`g\ge m^{1-1/R}`$. Taking $`1/R\le\eta`$ gives the
stated girth. For the arbitrary support take $`u=2r`$. The
residue count and exclusion of dyadics at least $`m/3`$
are unchanged. With $`D=2^{2r+7}`$ and $`R`$ fixed the
relation $`r=(1-o(1))\log_2\log_2 m`$ still holds.
For the two rims with repeated crossings take $`u=r`$.
The number bound $`3rmD^{-t}+1`$ is unchanged. The excluded
dyadics now start at $`m/(3D^t)`$. Taking
$`\delta=1/(2RC_r)`$ proves both upper bounds as before.
The lower bound on lengths follows from $`H`$.

In particular, finding a long dyadic by a bounded number of
crossings cannot be justified just by excluding short cycles
up to a constant or even up to the stated logarithmic scale.
The argument gives no exclusion of **all** dyadics below the
large-length threshold.

## Author checks and related work

Run `python3 check_sparse_rim_lengths.py` in this directory.
The [checker](check_sparse_rim_lengths.py) compares direct arc menus
with independent sums of digit contributions in five cases. The
case $`D=128,r=1`$ gives 512 totals for 49,152 matching edges.
The four smaller parameter tests check the arithmetic only. They
do not require the radix bound or exclude dyadics. A second test
evaluates 5,716 choices of alternating arc pairings for one through
five crossings. It runs through the possible first separation steps
of successive labels, with a sample digit placement and a full
sign table on the occupied prefixes only. This checks cancellation
on actual lengths. It does not enumerate large permutations or
test the asymptotic claim by sampling graphs. A separate finite
switching control starts with the identity matching of two
12,288-cycles. After 12,127 exchanges within two prescribed
intervals it checks that every two-link cycle has length at
least ten. Four links already cost at least eight edges counting
the intervening arcs. This control tests the exchange alone.

The 12 December 2026 UTC comparison extends
[the mixed-length screen](MIXED-LENGTH-SOURCES.md) and
[the ordered-passage searches](ORDERED-RIM-LINKS.md#comparison-on-12-december-2026-utc).

* For historical background on girth in this exact cubic class
  see [Shawe-Taylor and Pisanski](https://www.researchgate.net/publication/37537571_Cycle_Permutation_Graphs_with_Large_Girth).
  The switching here keeps the digit restrictions and imposes a
  separate minimum length under a link budget. It is an application
  of the familiar method of exchanging distant edges.
* The construction uses the familiar universal-set property of
  binary arrays. See [Naor, Schulman and Srinivasan](https://users.cms.caltech.edu/~schulman/Papers/splitters.pdf)
  for context. We give the short probabilistic estimate for the
  multiplicity needed here. [Bucić, Gishboliner and Sudakov, v1](https://arxiv.org/abs/2104.07633v1)
  get nearly linearly many distinct cycle lengths in Hamiltonian
  graphs of minimum degree three. They can use unrestricted
  numbers of chords. A sparse set at a fixed crossing budget does
  not contradict that result.
* [Schubr, edition 2](https://doi.org/10.5281/zenodo.24794725)
  assumes a conjugacy equation in the cubic two-layer graph.
  Both file digests and all twelve packaged SHA-256 entries matched.
  The uniform bound there concerns small cycles. Compare also
  [Gebendorfer](https://doi.org/10.5281/zenodo.20464721)
  on particular vertex-transitive families. The
  [eg15 repair test](https://github.com/1337isnot1337/solved-conjectures/blob/7231193577ccaa6c135854d421f0406545661e3b/research/erdos-gyarfas-conjecture/TWO-RING-OFFSETS.md)
  studies special lengths near a power with short exclusions.
* EvanDashRust gives [periodic](https://github.com/EvanDashRust/Conjecture-Killers/blob/9f1960760f180424f030c52ff1300efb348921c4/Research/Erdos64/work/structural/2026-11-29_periodic_two_rims.md)
  and [algebraic](https://github.com/EvanDashRust/Conjecture-Killers/blob/9f1960760f180424f030c52ff1300efb348921c4/Research/Erdos64/work/structural/2026-11-29_algebraic_two_rims.md)
  conditions forcing dyadics with few spokes. The
  [ordered bundle](https://github.com/EvanDashRust/Conjecture-Killers/blob/9f1960760f180424f030c52ff1300efb348921c4/Research/Erdos64/work/shore_push/OrderedRingBundle.md)
  has unmatched sites and avoids all dyadics. The
  [packing of several scales through an edge](https://github.com/EvanDashRust/Conjecture-Killers/blob/9f1960760f180424f030c52ff1300efb348921c4/Research/Erdos64/work/astra63/edge_scales.md)
  concerns possible minimum witnesses. The present examples instead
  allow small cycles and limit the length spectrum under an explicit
  crossing budget.

Additional search terms included cycle permutation graphs, two
layers, bounded spokes, matching path lengths, prefix reversals,
covering arrays and prescribed chord counts. Targeted checks included
GitHub code and issues, [Zenodo](https://zenodo.org/),
[DataCite](https://commons.datacite.org/),
[OpenAIRE](https://explore.openaire.eu/) and
[Hexagon Math](https://hexagonmath.org/). The specific digit and
spoke queries found no equivalent theorem in the returned records.
Some broader GitHub queries were rate limited or checked only on
their first page. This comparison does not establish priority.
