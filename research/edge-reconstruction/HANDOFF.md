# Harary edge reconstruction, 14 December 2026 handoff

[ProofAtlas rank 407, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
· [Claim, sources and status search](https://github.com/1337isnot1337/solved-conjectures/issues/2444)
· [Statement reference, §1](https://arxiv.org/html/2402.14986v2)

**Partial only.** Must two finite simple undirected graphs with at
least four edges and identical multisets of unlabelled single-edge
deletions, retaining all vertices, be isomorphic? I have neither
a full proof nor a counterexample. The claim is released.

The [first-layer argument](README.md) and [mixed reduction](REDUCTION.md)
force twelve alternating path orders if either second layer contains
an edge. The [inverse Laplacian test](RESOLVENT.md) forces at least two
eigenvalues of multiplicity at least three in the common exterior.
[CORE](CORE.md) gives the other possibility and symmetry bounds.
Here $L$ denotes the minimum-degree vertices after stripping isolates,
$d$ their degree, $T$ the vertices outside $L$ with residual degree
$d$ after removing $L$, $W$ the rest, and $q$ the number of edges
from $L$ to $W$. [The private-neighbor restriction](SLOTS.md) covers
$q=0$. These are necessary conditions only.

## Last argument to audit

This is an unreviewed candidate strengthening preserved at shutdown.
In the [unshared mixed case](MIXED.md) first move low incidences off
the multiple end until it has two, as in the reduction. On the five
vertices fix the exterior. All have $d-1$ external neighbors, none
low in the initial configuration. Let $F(b,c,e)$ be the signed weight
for a tree with edges $ab,bc,ce,bz$, where $a,z$ are the other two
labels. The [mixed switch](MIXED.md#uniqueness) makes this alternating
in $c,e$.

Delete $bz$. The deficient $z$ must be joined to a vertex of current
degree $d+1$. The only internal candidates are $b,c$. Any supported
external choice leaves the path $abce$ with single middle vertices.
Hence for each fixed $z$ the external sum is alternating in the other
four positions by the path rule, including zero orbits. Write
$\epsilon$ for parity relative to a fixed ordering. The signed
equation should therefore give constants $g_z$ with
```math
 F(b,c,e)+F(c,b,a)=\epsilon(a,b,c,e,z)g_z .
```
Fix $b,c$. Exchange $a,e$ and add. For $u_i=F(b,c,i)+F(c,b,i)$
this gives $u_a+u_e=0$ for every pair among the remaining three,
so all three vanish. Now the left side is $F(b,c,e)-F(b,c,a)$.
Cyclically sum over $a,e,z$ to get $g_a+g_e+g_z=0$ on every triple,
forcing every $g$ to vanish. Thus $F(b,c,e)$ is independent of $e$,
which together with antisymmetry in $c,e$ forces zero. This would
exclude every unshared mixed edge, even in the presence of paths.

## Possible consequence to check next

Assume this cancellation and $q=0$. The minimum-moving and shortest
path arguments in [CORE](CORE.md) appear to give degree $d+1$ on
$W$ even without independence of $T$. Call a vertex of $T$ large
when it has at least two low neighbors. The remaining mixed edges
would be shared with exactly two low neighbors at the large end,
by [removing a shared attachment](MIXED.md#passing-a-shared-attachment-to-the-other-graph).

* If $w$ in $W$ sees a large $y$, the last deletion argument in
  CORE for $yw$ needs another $T$ neighbor $v$ of $w$. If $v$
  misses $y$, make $v$ low. The large $y$ cannot lose a low
  neighbor at the final switch without violating $q=0$. Now $w$
  is single with low neighbor $v$ missing $y$, the forbidden case.
* If $v$ sees $y$, the edge is shared. Delete their shared low
  attachment at $y$. The new path contains $v,y$ and the two
  original low neighbors of $y$. Vertex $w$ sees the middle two
  but could have gained at most one endpoint. This conflicts with
  the [private-neighbor test](SLOTS.md#the-possible-fifth-vertex).
* This would leave a large vertex with all $d$ nonlow neighbors
  single and sharing one of its two low neighbors. Deleting one
  low attachment must promote every single sharing the other,
  since adjacent singles with a common low neighbor are forbidden.
  Hence at most one shares each and $d\le2$. The path reduction
  forces $d\ge2$. For $d=2$ the promotion gives a path with a
  vertex seeing at least three positions, impossible by the same
  test and the absence of private neighbors for a fifth position.

First audit the five-position equations and these changes of low
set. Even a successful audit leaves the **positive $q$ case**.
The common marked graph might have enough automorphisms to satisfy
all three bounds in CORE. An obstruction to those simultaneous
attachment moves is still needed.

## Evidence and limits

The earlier files through 5bbcbea91 had written self-checks, scoped
Markdown and GitHub math checks and whitespace checks. An exact
determinant sanity test compared the path and equal-length criteria
on all 512 six-vertex exteriors with four specified independent
vertices at $z=1,3$. All 1,024 comparisons agreed. The test does
not certify reconstruction. The last argument above was recorded
before further mathematical validation. No independent review,
Lean verification or claim of priority. Worker 1, batch 42ac63a3e2.
