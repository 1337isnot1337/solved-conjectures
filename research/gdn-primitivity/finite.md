# Exact maximum primitivity indices above order nine

Let $`A`$ be a primitive entrywise nonnegative matrix, diagonalizable
over the reals with nonnegative eigenvalues. Write $`n`$ for its order
and let
```math
h=\left\lfloor\frac{n-1}{2}\right\rfloor,\qquad
L=n-1+h.
```
We test whether $`A^L`$ can have a zero entry. A proof that the
Boolean formula below is unsatisfiable gives an upper bound of $`L`$
on the primitivity index. [Newton's triangle chain](README.md#sources)
attains this bound.

The reduction combines the [walk theorem](walks.md), the
[variation theorem](variation.md) and the parity count for individual
entries used by Newton. For the computer-assisted step we give the
formula, lists of directed graphs with reproducible exclusions, an
optional graph generator and a separate checker for the propositional
refutation. All searches are over finite sets. No test uses approximate
eigenvalues.

## Necessary conditions for a counterexample

Fix $`u,v`$ with $`(A^L)_{uv}=0`$. Allow $`u=v`$. On the support
digraph set
```math
a_i=\mathrm{dist}(u,i),\qquad b_i=\mathrm{dist}(i,v).
```
The graph is strongly connected, so these integers are in $`[0,n-1]`$.
Transposing and interchanging the endpoints if necessary, arrange that
$`\max a_i\ge\max b_i`$. Sort vertices in increasing lexicographic
order of $`(a_i,b_i)`$, starting at zero. Thus $`u=0`$.

**Distances and rank.** There is a loop, since the trace is positive.
Indeed the spectral radius is positive by primitivity. At any loop
vertex $`i`$, we must have $`a_i+b_i>L`$, since we could pad a shorter
route with loops. Consequently
```math
\max a_i\ge D=\lceil (L+1)/2\rceil.
```
Every shortest path of length $`d`$ gives a triangular minor of order
$`d`$ with positive diagonal, taking the first $`d`$ path vertices as
rows and the last $`d`$ as columns. An arc skipping forward on this
path would shorten it. In particular $`p=\mathrm{rank}\,A\ge D\ge3`$
in the orders tested. The sums of order-two and order-three principal
minors are both positive, being elementary symmetric functions of
the eigenvalues. This requires two loops and either three loops or a
directed triangle, by the signs of the determinant terms.

Every distance level up to $`\max a_i`$ occurs. With $`s=n-1-D`$
extra vertices at most, this gives
```math
i-s\le a_i\le i,\qquad
i\to j\ \Longrightarrow\ j\le i+1+s.
```
Indeed $`a_j\le a_i+1`$ for any arc. Also $`a_v\le 2n-3-L`$ by
applying (1) of the walk theorem to a shortest path from $`u`$ to $`v`$.

**Short cycles.** At any vertex $`i`$, concatenate the two shortest
paths defining $`a_i,b_i`$. This walk has length $`d=a_i+b_i`$ and
at most $`\min(a_i,b_i)`$ repeated visits $`r`$, since both paths are
simple. For a vertex on a directed two-cycle, the walk theorem gives
a positivity threshold at most $`n-1+r`$. Thus both distances exceed
$`h`$. For a vertex on a directed triangle we need $`d-3r<0`$ by (2).
This requires $`a_i,b_i>0`$, $`b_i<2a_i`$ and $`a_i<2b_i`$.

**Parity.** For an entry of the powers from index zero through $`L`$,
charge the length of an initial zero run and the lengths of all other
zero runs rounded up to even, including a final zero run. This total
is at most $`n-1`$. Indeed for nonsingular $`A`$ the entry agrees at
all these times with an exponential polynomial with at most $`n`$
terms. For singular $`A`$ start at time one with at most $`n-1`$
terms and restore the initial sample at a cost of at most one.
Primitivity gives eventual positivity, and the proof of the
[zero count](walks.md#the-bound-on-the-number-of-gaps) applies in both
cases. In particular the samples cannot all be zero.

List the positive sample indices. Let $`k`$ be the number of parity
changes along this list, and $`e`$ be one if the last index has
parity opposite to $`L`$, zero otherwise. The charge is
$`L-k+e`$. Between consecutive positive indices with difference $`d`$
it counts $`d`$ if even and $`d-1`$ if odd. The initial run costs its
length and the final run incurs the extra $`e`$. Taking one index from
each block of the same parity and omitting the last block when $`e=1`$
gives an alternating list of length
```math
1+k-e\ge L+1-(n-1)=h+1
```
ending in the parity of $`L`$. Use its last $`h+1`$ indices. We impose
this condition for every entry in row $`u`$ and column $`v`$.

## From the conditions to clauses

In [cover.py](cover.py), `candidate` builds the following formula.
Each directed arc is a Boolean variable and exactly one of $`n`$ target
variables is true. The procedure `either` encodes a disjunction $`z`$
of literals $`x_i`$ by all implications $`x_i\Rightarrow z`$ and the
single converse $`z\Rightarrow\bigvee_i x_i`$. Negation gives
conjunctions. The threshold procedure updates the condition that at
least $`j`$ inputs seen so far are true, in decreasing order of $`j`$.

For each $`0\le k\le L`$, $`w_k(i)`$ records reachability in exactly
$`k`$ steps from zero, and $`z_k(i)`$ reachability in exactly $`k`$
steps to the selected target. Starting with the singletons, form
each step by Boolean multiplication by the arc matrix or its
transpose. All conjunctions $`w_k(i)\land z_{L-k}(i)`$ are forbidden.
For the parity test, read the successive reachability bits of each
vertex. The state for $`j`$ accepted indices can be set from state
$`j-1`$ upon seeing a true bit at time $`k`$ with
$`k+h+1-j\equiv L\pmod 2`$. Read the states in descending order
so a time is used only once.

Cumulative disjunctions through $`k`$ give $`a_i\le k`$ and
$`b_i\le k`$. Require all vertices to be reached in these two
searches and in the reversed search from zero by $`n-1`$ steps.
Use the cumulative bits for the ordering, distance bounds and
short-cycle restrictions above. In the loop test, smaller values
$`a_i\lt h`$ are covered by testing $`a_i\le h`$ and
$`b_i\le L-h=n-1`$ together. For a triangle the condition
$`a_i\le k\Rightarrow b_i\le2k-1`$ for $`1\le k\le h`$ suffices once
distance zero is forbidden, since larger $`k`$ impose no restriction.
Apply this also with $`a,b`$ interchanged.

Thus every counterexample would give a satisfying assignment. No
realizability assertion in the opposite direction is needed.

## Removing families of supports

Each line of an order-$`n`$ file `n.cuts` encodes a graph $`G`$ by a
hexadecimal integer with bit $`ni+j`$ for arc $`i\to j`$, least
significant bit numbered zero. For each line the procedure `obstruction`
in [cover.py](cover.py) rederives a contradiction for **all** matrix
supports contained in $`G`$ and satisfying our hypotheses, including
$`p\ge2`$. We therefore add one clause requiring the presence of
at least one arc outside $`G`$. The following tests suffice.

1. For each vertex compute the set of positive return lengths through
   $`2n`$ by repeated Boolean multiplication. Form the additive closures
   of unions of these sets, with zero included and lengths above
   $`2n`$ discarded. Each closure produces a potential set $`S`$ as in
   [the deletion argument](variation.md#exclusions-valid-after-deleting-arcs).
   The code skips the trivial monoid and the one containing one. Every
   other monoid contains at least one complete return set, so $`S`$
   is nonempty. Compute the charge through $`2n`$ by placing a positive
   sample at $`2n+1`$. A charge exceeding $`n-|S|`$ excludes $`G`$.
2. Record the forced positive complementary determinants at equality.
   Include the empty determinant and, when only two loops are possible,
   the minor on those two vertices by the order-two sum. The
   [cycle expansion](variation.md#exclusions-valid-after-deleting-arcs)
   tests whether these signs are possible.
3. For each cycle vertex set test whether at least two of its vertices
   lie only on cycles with that vertex set. If so, use the
   [top coefficient restriction](variation.md#a-cycle-forced-at-several-vertices)
   with the truncated charge for that set.

Simple cycles are found by starting at their least vertex and extending
without repeated vertices until an arc back to the start occurs. The
search also allows extensions past that arc. For sign tests, cycles
with identical vertex sets can be grouped since all their weights are
nonnegative. The recursively computed options for $`e_k(B)`$ are
**possible strict signs**. A positive sum needs some positive summand,
and a negative sum needs some negative summand. Thus take a union of
possible signs over summands in each expansion, then an intersection
over the choices of vertex at which to expand. Zero requires neither
sign. The recursion decreases $`|B|`$. It uses the exact signs of
forced determinants when available, testing each such determinant
separately by expansion. A singleton loop sum can only be positive
or zero. Every set containing all possible loop vertices has a positive
order-two sum by the last paragraph of the variation proof.

The [optional generator](generate.py) repeatedly finds a model, fills
in arcs while preserving the missing length and tries to exclude the
larger graph. Only the output lists matter. There is no assumption
that the generator tried all graphs, that any graph is maximal or
that any Boolean solver answered correctly.

## Checking coverage

[verify_cover.py](verify_cover.py) writes the formula with the justified
extra clauses, then obtains proposed proof clauses from Glucose 4
through Python-SAT. Deletions are ignored. The [checker](rup.cpp)
reads the formula and checks each added clause by reverse unit
propagation. Temporarily assume the negation of every literal in that
clause. The checker requires a contradiction using only the preceding
clauses. The only inference is to set a literal true if all other
literals of a clause are false. An entirely false clause gives a
contradiction. This proves the added clause by implication.

Two watched literals per stored clause locate possible unit clauses.
A replacement watch must be nonfalse. If there is none then the
other watch is forced. Trial assignments are removed before using
the new clause. Units at the permanent level are retained. Success
requires an actual contradiction at that level, which may occur before
the last proposed proof clause.

## Reproduction

From the directory containing this file, with Python 3.12 and a C++17
compiler available as `g++`, run

```sh
python3 -m pip install python-sat==1.9.dev27
python3 -B verify_cover.py
```

To retain the proposed proofs and repeat the check without using a
solver, run

```sh
mkdir -p /tmp/gdn-proofs
python3 -B verify_cover.py --save /tmp/gdn-proofs
python3 -B verify_cover.py --replay /tmp/gdn-proofs
```

The `--cuts-only` option verifies the graph exclusions alone and
**does not** verify coverage. One can supply a list of orders to run
only those cases. To explore generation independently, run
`python3 /path/to/generate.py 12` in a scratch directory. The search
order may change the lists.

## Checked results

For each order the formula with the additional clauses was refuted.
The following counts refer to the supplied graph files. The last
column counts the base clauses and added proof clauses up to the
first permanent contradiction in the replay here. Proof lengths can
differ with a different generator.

| Order | Variables | Base clauses including exclusions | Gap exclusions | Determinant exclusions | Top coefficient exclusions | Contradiction at clause |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 5303 | 19663 | 0 | 0 | 0 | 20845 |
| 11 | 7403 | 27440 | 3 | 0 | 0 | 28525 |
| 12 | 9305 | 35020 | 324 | 3 | 0 | 48215 |
| 13 | 12299 | 46181 | 181 | 184 | 0 | 68663 |
| 14 | 14931 | 59470 | 2369 | 1188 | 15 | 125859 |
| 15 | 18977 | 72544 | 1576 | 0 | 0 | 168832 |

Together with the lower bound this gives
```math
(\mathrm{MIP}_{10},\mathrm{MIP}_{11},\mathrm{MIP}_{12},
 \mathrm{MIP}_{13},\mathrm{MIP}_{14},\mathrm{MIP}_{15})
=(13,15,16,18,19,21).
```

The upper bounds here depend on the computer-assisted proof. The
calculation proves nothing about the next order or which supports
attain the maxima.
