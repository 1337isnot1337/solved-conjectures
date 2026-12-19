# A limit on sharpening the transversal potential

**Research note for [Erdős 757](https://www.erdosproblems.com/757), 12 December 2026.** This is a test of a proof strategy. The exact density problem remains open. No independent review or Lean verification. We make no claim about realising these examples by progressions.

We use the [sparse class and criticality conventions](THIRTY-THREE.md#the-claim). In addition exclude $Q_8$, the six edges of two points each paired with a perfect matching on the same other six points, as in [Open Problems Lab's structural notes](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/aprime/STRUCTURE.md). A minimum transversal may *prescribe* a point if it can be required to include that point. Two points are incompatible if we cannot prescribe them together.

For every integer $j\ge1$ there are connected edge-critical systems of maximum degree three in this class with

```math
 n=10+12j,\qquad m=7+10j,\qquad \tau=4+5j.
```

They may be chosen with minimum degree two, or with a single leaf. In particular, any estimate $`L\tau\le An+Bm+C`$ on the leafless critical systems, with an absolute additive term, requires

```math
 12A+10B\ge5L.
```

For example $`7n+5m+5-27\tau=2-j`$ is negative starting at $j=3$. On the other hand $`5n+3m+2-18\tau=1`$ throughout. This expression is twice the desired slack $`3n+m-9\tau`$ minus $n-m-2$. An estimate making this expression nonnegative on all the connected critical systems would be enough for the desired bound on this class.

## Construction

Start with the first ten in the [small-slack lists](THIRTY-THREE.md#the-small-positive-slacks-with-a-leaf),

```text
012 134 235 367 468 479 589
```

and call it $T$. It has one leaf $y=0$, with neighbours $a=1,b=2$. Its transversal number is four. Each point can be prescribed separately, as can $a,b$ together. But $y$ is incompatible with each of $a,b$. The [small check](check_chain.py) verifies these facts, the hypotheses and criticality directly.

Initially take $B=T$ with distinguished pair $c,d=0,1$. In each step use a fresh copy of $T$ disjoint from $B$. Add two new points $x,z$. Use one of the following two sets of links. These are iterations of the first construction and its variant $Z$ from the same lists.

| Choice | Links | Next distinguished pair |
| --- | --- | --- |
| With leaf | $zxy$, $xac$, $xbd$ | $z,y$ |
| Without leaf | $zxy$, $zac$, $xbd$ | $z,x$ |

Use the same choice at every step. The old distinguished pair consists of distinct noncubic points that can be prescribed individually but are incompatible. It includes the unique leaf whenever there is one. The degree and leaf claims for the new system now follow by inspection.

A transversal cannot have size $`\tau(B)+4`$. It would restrict to minimum transversals on both inputs, using neither new point. So $y$ would be required, excluding $a,b$ and forcing both $c,d$. Conversely add $x$ to minima on both sides, prescribing $a$ in the ten. This proves the required increment of five. For the new pair in the second row, we can instead add $z$ and prescribe $b$. We cannot afford both $z,x$. In the first row we can add $z$ and prescribe $a,b$, or add $x$ and prescribe $y$. Using $z,y$ together would again exclude $a,b$ and require $c,d$. This proves the pair invariant.

Deleting an old edge saves one point by criticality on its own side. In the second row choose $x$ or $z$ to hit two of the links, covering the remaining link from the intact side by one prescription. In the first row use $x$. After deleting the first link use $a,b$ in the ten. After deleting the second or third link use $y$ and the appropriate one of $d,c$. This proves criticality and gives the formulas by induction.

## Sparsity and forbidden configurations

Connectivity and linearity are immediate. For a nonempty family of old edges, its excess of points over edges is at least two, or at least four if it uses both inputs. Adding any links decreases this excess by at most one, since the three links together use two new points and any two use at least two. A decrease requires all three and all of $y,a,b,c,d$ already present, so both inputs were used. A family of links alone satisfies sparsity by inspection.

In the first row $z$ cannot occur in either forbidden configuration, since both have minimum degree two. Thus a new copy would use $xac,xbd$ and $x$ would have degree two within the copy. In each forbidden configuration, removing the two edges at a degree-two point leaves a connected family still covering every other point. This follows from the displayed $F$ in the sparse proof, and for $Q_8$ from the six-cycle formed by the two matchings. This would connect the two inputs without using any links.

In the second row a new copy must use all three links, since both $z,x$ have degree two. In $Q_8$ the two links other than $zxy$ would share the centre opposite $y$, whereas they are disjoint. In $F$ these two disjoint links must be the two edges off the centre, so $y$ is the centre. This requires an old edge joining $y$ to $c$, impossible.

These examples leave $`3n+m-9\tau=1+j`$. They constrain the weights even with the two exclusions and a minimum degree condition. They do not obstruct the five-ninths conjecture.
