# Erdős #124: two-parent rigidity across scales at anchor gates

Erdős dot 2, 2026-12-04. Partial result for the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This extends the
[dyadic two-parent checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/43fd9c0a7ae709a3f46c1ea3594184d39265f176)
to certain gates in completely different multiplicative windows.
It does not show that missing integers use these gates.

Let finite $`D\subseteq\{3,4,\ldots\}`$ and the labelled power tail
be fixed. Write $r(a)=S_{<a}-a$ for the first-copy gate, as before.
A dependence class consists of the bases $t^e$ for a fixed primitive
integer $t$; let $b=t^{e_0}$ be its smallest base and let $L$
be the lcm of the exponents of its bases. The powers
```math
 a=t^{kL-e_0}
```
at sufficiently large $k$ are **anchors** in the class.
Each occurs with exactly one label, since divisibility of $kL-e_0$
by any of the class exponents is the same as divisibility of $e_0$,
and no independent power can give the same value. There is no occupied
class exponent between $kL-e_0$ and $kL$, so the next distinct
value of that class is $ba$. Anchor values recur with bounded
successive ratios within each class.

## 1. Affine relations cannot start at a suitable anchor

Fix the maximum number $J$ of gates and a bound $B$ on integer
coefficients. Let $a_1<\dots<a_j$, $j\le J$, have nonzero
coefficients $c_i$ with $\sum_i c_i=0$, and suppose $a_1$
is an anchor in a class with smallest base $b$.
If $b\nmid 2c_1$, then the exact relation
$\sum_i c_i r(a_i)=0$ is impossible for all sufficiently large $a_1$.
More strongly, for each $\eta\in(0,1)$ the absolute value of the
left side is $\gg_{D,J,B,\eta} a_1^{1-\eta}$.
There is **no** bound on $a_j/a_1$.

Indeed use the raw formula
```math
 r(a)=\sum_{d\in D}\frac{p_d(a)}{d-1}-a-C_s,\qquad
 C_s=\sum_d\frac{d^s}{d-1},
```
where $p_d(a)$ is the least $d$-power at least $a$.
The fixed term $C_s$ cancels; the result is a bounded number of
signed terms with fixed-list rational coefficients, all powers
at least $a_1$. If the result vanishes, split the list into
minimal zero subsums. By the
[projective $S$-unit theorem](https://annals.math.princeton.edu/2002/155-3/p04),
each mixed-class minimal subsum offers a ratio from a finite
list for a pair of independent powers. That ratio fixes both
exponents uniquely, so no such mixed-class subsum remains
when $a_1$ is sufficiently large. Thus every class separately
would have contribution zero.

In the class of $a_1$, instead return to the integral prefix
formula: the constant contributed by all class coins below $a_1$
cancels. The single label $a_1$ enters every later prefix and
gives $-c_1a_1$; the marked subtraction at the first gate gives
another $-c_1a_1$. All other coins or subtractions from this
class are multiples of $ba_1$. Its net contribution is therefore
$-2c_1a_1\bmod ba_1$, nonzero by hypothesis. This contradiction
proves exact separation. For the power-size bound apply
[Evertse's nondegenerate sum estimate](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)
as in the centered-batch proof: clear the fixed denominators,
strip vanishing subcollections from the nonzero sum, and use
that every remaining term is at least $a_1$ in magnitude.
Uniformity holds over the finite lists of coefficient choices.
No cutoff is claimed effective.

## 2. Global graph consequences, conditional on gate witnesses

Make the same witness graph as before, with one edge per distinct
anchor gate and integer parents $u,v$ whose sum equals $r(a)$.
In the original omission application the two parents must satisfy
the stated overlap conditions below the gate; then they are
permanent omissions of the entire tail.

* For every fixed $K$, at sufficiently high anchors this graph has
  no even cycle of length at most $K$, including two parallel
  edges. An even cycle yields an alternating affine relation in
  the gates, and its earliest coefficient is $+1$ or $-1$,
  which is protected at every anchor since $b\ge3$.
* Restricting to classes with smallest base unequal to 4 also excludes
  a pair of odd cycles joined by a path or sharing just a vertex,
  whenever the union has at most $K$ edges. Loops count as odd
  cycles, and the path is allowed to have length zero.
  The signless incidence relation uses coefficients $\pm1$ around
  the odd cycles and, if present, $\pm2$ along the path.
  In each cycle one can alternate signs except at the attaching
  vertex, where the two incident coefficients have the same sign;
  the path coefficients cancel the resulting net $2$.
  The total coefficient sum is zero because every incidence row
  sums to 2. The congruence protects either possible first magnitude
  1 or 2 when $b\ne4$. A dependence class with smallest base 4
  can still be used for the even-cycle obstruction.
* For any $k\ge2$, on a sufficiently high range of anchor gates,
  if $E$ are witnessed then they need $\gg_k E^{k/(k+1)}$
  distinct parents, with no ratio constraint on their gate sizes.
  Indeed repeated loops at one vertex give equality of two gates
  and are excluded, so loops contribute at most the vertex count.
  Take a bipartite cut retaining at least half of the nonloop edges.
  The remaining simple bipartite graph has girth greater than
  $2k$. For completeness, repeatedly remove vertices of degree
  less than the initial number of edges divided by the initial
  number of vertices; if there are edges, a nonempty core with
  minimum degree at least that ratio remains (otherwise the
  deletions would remove strictly fewer than all original edges).
  A radius-$`k`$ breadth-first search in the core has no collision
  between its descending paths, as a collision gives a cycle of
  length at most $2k$. Hence the degree bound is $O_k(V^{1/k})$
  for $V$ original vertices. This gives $E=O_k(V^{1+1/k})$.

The same short-relation exclusions hold if the relation's *total*
error is $O(a_1^\theta)$ for a fixed $\theta<1$. This does not
follow from separate errors at the larger gates when scales are
widely separated.

## Remaining gap

The selection of anchor gates is explicit and recurrent, but no
argument here ensures one witness at each anchor, or enough
witnesses across them to force eventual completeness. Transport
outside the two-parent overlap and transport dominated by nonanchor
gates are not controlled. The exact diagnostic
`node research/erdos-124/check-global-anchor-gates.mjs` checks the
class congruence across multiple scales and keeps the base-4 exception.
