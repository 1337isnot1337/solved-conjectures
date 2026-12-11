# Adding a source and a sink for one extra copy

Use the matrix $`c`$ of [the tour construction](tour.md) from a semi-transitive orientation, including $`c(u,u)=0`$. A count vector $`h`$ is admissible if $`h(v)-h(u)\le c(u,v)`$ for all $`u,v`$. The admissible vectors can be [interpolated by unit increments](width.md) between any coordinatewise ordered endpoints.

We call a sequence of such increments a **saturated path of period** $`k`$ if it ends at its starting vector plus $`k`$ in every coordinate, and for every ordered pair $`u,v`$ the difference $`h(v)-h(u)`$ attains $`c(u,v)`$ somewhere on the path. Assume $`k\ge1`$. This gives a representing word. Edge differences lie in a two-element interval, and nonedge differences attain values two apart. A path can be rotated at any visited vector by translating the initial part by $`k`$. Visiting a constant vector allows us to start at zero.

## Insertion theorem

Let $`x`$ be a source and $`y`$ a different vertex that is a sink. Suppose one of the following holds.

1. There is no directed path from $`x`$ to $`y`$.
2. The edge $`x\to y`$ exists and every vertex is reachable from $`x`$ or can reach $`y`$, allowing a path of length zero.

Put $`B=V\setminus\{x,y\}`$, assumed nonempty. On $`B`$ the restricted matrix is the matrix of the induced orientation, since a path between other vertices cannot use a source or sink internally.

Suppose on $`B`$ we have a saturated path of period $`k`$ visiting a vector $`b`$ with

```math
 1-c(z,x)\le b(z)\le c(y,z)-1\qquad(z\in B).
 \tag{1}
```

Then we have a saturated path on $`V`$ of period $`k+1`$. In particular $`b=0`$ is allowed.

**Retaining a constant vector.** If every strict predecessor of $`y`$ is adjacent to it, or every strict successor of $`x`$ is adjacent to it, the new path may also be taken through a constant vector. The predecessors and successors here are in the reachability order.

**Iteration.** For example, delete such pairs successively, imposing the additional hypothesis about retaining a constant vector at every deletion except possibly the first. Suppose the remainder admits a saturated path through zero with period at most half its order. Reinsertion in reverse order adds one copy for each two restored vertices, proving $`R(G)\le\lfloor n/2\rfloor`$. One possible remainder is a clique, using one permutation in orientation order. Another is any graph on at least four vertices with a transitive induced orientation. Indeed a realizer of its reachability order gives a concatenation of permutations through equal counts. Each incomparable pair appears in both orders, giving saturation. The dimension bound of Hiraguchi applies here, as in [Akgün, Gent, Kitaev and Zantema](https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf).

## The extra part of the path

Use the usual vectors

```math
 P_u(z)=c(u,z),\qquad M_u(z)=2-c(z,u).
```

They are admissible by the triangle inequality. Write $`\mathbf1`$ for the all-ones vector. Extend $`b`$ to $`I`$ by setting $`I(x)=0`$ and $`I(y)=-1`$. Put $`F(x)=2`$, $`F(y)=1`$ and $`F(z)=b(z)+1`$ on $`B`$. Between $`I`$ and $`F`$ we can pass through all four of the vectors $`P_y-\mathbf1,M_y-\mathbf1,P_x,M_x`$. In the first case of the theorem the order is

```math
 I\le P_y-\mathbf1\le M_y-\mathbf1\le P_x\le M_x\le F.
 \tag{2}
```

The middle inequality follows from $`c(x,z)+c(z,y)\ge c(x,y)=1`$. In the second case use

```math
 I\le P_y-\mathbf1\le P_x\le M_y-\mathbf1\le M_x\le F.
 \tag{3}
```

Here the middle inequality uses $`c(x,z)+c(z,y)\le1`$. Both terms are at most one since $`x`$ is a source and $`y`$ a sink, and at least one is zero by hypothesis. The inequalities on either side follow from the triangle inequality with $`c(y,x)=1`$.

In both cases the first and last inequalities use (1) and $`c(y,x)=1`$. The endpoints are admissible. To check this, (1) gives $`-1\le b(z)\le1`$, and the chains just shown give $`-c(z,y)\le b(z)\le c(x,z)`$ by using $`M_y-\mathbf1\le M_x`$ and $`P_y-\mathbf1\le P_x`$. Together with $`c(z,x),c(y,z)\ge1`$ for $`z\in B`$, these bounds give every inequality involving $`x`$ or $`y`$ at $`I,F`$. The difference between $`x`$ and $`y`$ is one at both endpoints.

Interpolate along (2) or (3). All differences involving $`x`$ or $`y`$ now attain the required extremes. The old coordinates on $`B`$ have moved just once each in total.

For the constant-vector assertion, if every strict predecessor of $`y`$ is adjacent to it, then $`P_y-\mathbf1\le0`$. Either following vector is nonnegative, so we can include zero. Likewise, if every strict successor of $`x`$ is adjacent to it, then $`M_x\ge\mathbf1`$. Either preceding vector is at most $`\mathbf1`$, so we can include $`\mathbf1`$.

## Lifting the old part

Rotate the old path to start at $`b`$. Append a path from $`F`$ to $`J=I+(k+1)\mathbf1`$. We have $`F\le J`$ because $`k\ge1`$. For each old vector $`h`$ in turn, visit

```math
 H(z)=\max\left(\{F(z)\}\cup\{1+h(i)-c(z,i):i\in B\}\right).
```

This is admissible by the triangle inequality and closure under coordinatewise maxima. On $`B`$ it agrees with $`h+\mathbf1`$ by admissibility of $`h`$, using $`i=z`$ for equality. The extensions increase weakly and stay at most $`J`$ by admissibility of $`J`$. Interpolate between them and to the endpoints. The old differences still attain every required value, completing the proof.

## What the reduction needs

An arbitrary representing word on $`B`$ need not give the assumed saturated path through the required range. Even with a path through zero, a new path need not visibly pass through equal counts if both extra hypotheses fail. The theorem alone leaves the general conjecture open.

## Finite checks

Run `python3 check_insertion.py` from this directory with assertions enabled. [The script](check_insertion.py) checks every eligible pair for all forward arc subsets through order five, then takes the first 80 fixed-seed samples at each of orders six through nine, discarding orientations that fail semi-transitivity. It uses the generators and tests in [check_schedule.py](check_schedule.py) and [check_tours.py](check_tours.py). The old path visits translations of all rows. Through order five we also use the upper or lower bounds from (1) as starting vectors when they differ from zero.

The columns group insertions by the two cases in the theorem. Each case has a column without the additional hypothesis for a constant vector and a column with it.

```text
n    1 without    1 with    2 without    2 with
3            0        12            0         5
4            0        99            0        43
5            0      1361            8       630
6            1       565            2        25
7            0       494            0        10
8            1       449            0         8
9            8       627            0         2
```

The checks include admissibility, the required constant vector when applicable, saturation in both directions, multiplicities and direct tests of all two-letter projections in 4,350 words. This written argument has no independent review or formal verification.
