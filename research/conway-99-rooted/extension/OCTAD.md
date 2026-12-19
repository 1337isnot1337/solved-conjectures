# The matching octad in a shortest marking

**Conditional exclusion, 12 December 2026.** In the notation of the [third-fibre argument](THIRD.md), $h=2$ is impossible. Thus in the $178/9$ case **at least three and at most seven** members of the third fibre miss the six-cycle. The proof uses a finite enumeration. Neither the other values of $h$ nor the alternative minimum $196/9$ are decided here. The exclusion concerns a matching octad with this particular marking.

## The 27 points

Write $O$ for the support of odd $q$, and call the points of $q=2$ high. At $h=2$ we have

* two points $L$ of value $-1$, in the third fibre $G$,
* six points $D$ of value one, off $G$,
* sixteen high points, one of them $\zeta$ in $G$.

As shown [earlier](THIRD.md#the-first-remaining-value) using [Zhang's binary octad bound](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/binary-octad-zero-layer.md), $O=L\cup D$ induces a matching in which the two members of $L$ are not mates. Each outside point has zero or two contacts with $O$. Every high point sees either no members of $O$ or one of each sign of $q$. In particular the high points form an independent set by $Aq=0$ there.

Use the switch and the colour permutation to label the three contacts of $\zeta$ in $W$ as $C_0,C_1,R_0$. Every other point of $G\setminus L$ has one contact with $W$. The six vertices of $W$ each need two contacts in $G$, so the nine single labels are determined with multiplicity.

At $w\in W$ the equation for $Aq$ and the six neighbours already in the marking give

```math
\sum_{y\in N(w)\cap Y} q_y=12,\qquad \lvert N(w)\cap Y\rvert=8 .
```

The two neighbours in $G$ have total value two if $w$ touches $\zeta$ and zero otherwise. The other six in $Y$ have values one or two since they touch $W$ and lie off $G$. Thus each of $C_0,C_1,R_0$ sees two points of $D$ and the other three see none. Each point of $D$ has only one contact in $W$.

In fact $\zeta$ has **no** contacts in $O$. All its neighbours in $Y$ have $c=0$. To see this, sum the three common-neighbour equations with $C_i$. The total is four, used by the two points of $S$ neighbouring $\zeta$ and by $R_0$. This excludes the four $D$ points of $C$ type. Each of the other two touches $R_0$, and the edge $\zeta R_0$ already has common neighbour $C_1$. Thus $\zeta$ sees no member of $D$, hence none of $L$ either by the high-point rule. Its mate in $G$ has an $R$ label by the same $c=0$ condition and cannot have label $R_0$ since they already share $p$.

Use the following order, with indices starting at zero.

| Indices | Points | Labels in the six-cycle |
| --- | --- | --- |
| 0–2 | $a,b,p$ | none |
| 3–8 | $C_0,C_1,C_2,R_0,R_1,R_2$ | induced six-cycle |
| 9–10 | $L$ | none |
| 11 | $\zeta$ | $C_0,C_1,R_0$ |
| 12–20 | the other nine points $K$ of $G$ | $C_0,C_1,C_2,C_2,R_0,R_1,R_1,R_2,R_2$ |
| 21–26 | $D$ | $C_0,C_0,C_1,C_1,R_0,R_0$ |

[The pattern generator](octad.py) lists the matchings of $O$ up to swapping the members of $L$ and the two points of each label in $D$. It then lists the matchings of $G$ up to exchanging equal labels in $K$, keeping $L$ fixed individually. Mates cannot share a label since they share $p$, and we restrict the mate of $\zeta$ as above. These swaps preserve the assigned data at each step. This gives 12 choices for the first matching and 348 for the second.

The only unspecified edges on the 27 points now go from $K$ to $D$. Every member of $D$ sees two points of $G$, since it is outside the closed neighbourhood of the triangle. Two of these twelve contacts go to $L$ by the octad matching. [The enumeration](octad.cpp) fills the remaining ten with every possible choice at each member of $K$ giving zero or two contacts in $O$. It limits every partial graph to one common neighbour for an edge and two for a nonedge.

## Placing the other fifteen high points

For any current induced block $H$ put

```math
\rho(i,j)=2-H_{ij}-(H^2)_{ij}\qquad(i\ne j).
```

This is the number of common neighbours still needed outside the block. On completing the 27 points the remaining vertices are $F$, the fifteen high points and 33 points with $q=0$ outside $G$. Only the fifteen have two neighbours in $W$. Hence the multiset of their label pairs is given by the numbers $\rho(i,j)$ inside $W$. Two pairs are entirely in $C$ and three entirely in $R$, as each same-side pair needs one extra witness beyond $W$ and $\zeta$ accounts for one such pair in $C$. Call these five points signed. They have $d=2$ or $-2$. The other ten have $d=0$.

The contacts of each new high point $y$ within the 27 are exactly

1. the prescribed pair in $W$,
2. two points in $K\cup L$,
3. one point of $D$ if there is a contact in $L$, and none otherwise.

At most one member of $L$ is used. The two contacts in $K\cup D$ have signs $d=\pm1$ adding to $-d_y$ by the equation for $Ad$. All other neighbours have $d=0$. Thus at a signed high point both signs are opposite to its own.

For $9\le i\le26$, the required number of neighbours among the fifteen is

```math
m_i=(6-3q_i-(Hq)_i)/2 .
```

At $11\le i\le26$ the required number among the signed five is

```math
s_i=(1+d_i(Hd)_i)/2 .
```

Indeed $d_i=\pm1$ and each signed high neighbour contributes $-2d_i$ to $Ad$ at $i$. The tests require $s_i$ integral between zero and $m_i$ and $\sum_{i=11}^{26}s_i=10$. The lower bound on $s_i$ at members of $K$ can be applied as soon as their neighbours in $D$ are proposed.

The code lists every placement of each pair with these sign restrictions. It enforces $(H+I)x\le2\mathbf1$ for the contact vector $x$ and decrements the common-neighbour capacities for all pairs in the support, with the $W$ pair already accounted for by its prescribed multiplicity. Pairwise intersections of the proposed supports are at most two. It uses the $m_i$ slots at $L$, and $s_i,m_i-s_i$ slots at the other indices, distinguishing the signed and unsigned placements. At $L$ it also checks $Ad=0$ on completion. It branches on a pair with fewest available choices. Rows for equal label pairs are sorted by contact mask, since their vertices are mutually nonadjacent and have no other distinctions. This supplies the entire 42-point induced block, with all high points mutually nonadjacent.


## Testing the spectrum exactly

For every induced graph with adjacency $H$ the matrix

```math
M=27I-9H+J
```

is positive semidefinite. It is the corresponding principal block of 63 times the negative orthogonal projection. The code uses a 40-point principal block on the 42 points, omitting 2 and 26. These omissions are only for convenience. A failure on the smaller block suffices.

The C++ step rejects negative leading minors using fraction-free elimination. Every order-$`t`$ minor of $M$ is divisible by $9^{t-1}$ by subtracting the first row from the others. Divide by this factor. For the scaled minors the elimination update is

```math
a'_{ij}=(a_{kk}a_{ij}-a_{ik}a_{kj})/p ,
```

where $p$ is nine at the first step and the previous scaled pivot thereafter. This follows from the bordered minor identity applied to the leading block. The pivots are the scaled leading principal minors. A zero pivot passes the candidate to the final test. Updated entries beyond $2^{61}$ in absolute value also pass it on without further elimination. Thus both products and their difference fit in signed 128-bit integers. The code asserts exact division.

## Finding a missing witness

The remaining 57 points consist of $F$ and the 33 points off the triangle neighbourhood missing $W$. Therefore **every outstanding pair witness involving a member of $W$ must lie in $F$**. We need only find one pair missing all possible witnesses. We test pairs of a member of $W$ with one of indices 9 through 41.

A proposed member of $F$ has the following contacts on the 42 points.

* One of $a,b$. The two choices are interchangeable on this block, so use $a$.
* A single $w\in W$ with sign $\epsilon=1$ for $C$ and $-1$ for $R$.
* A single $g\in G$. Its $d_g$ must be zero or $\epsilon$ by the signs of its two fibre contacts.
* A subset of $D$ of size $t$. This is one if $g\in L$ and zero or two otherwise, by the octad bound.
* Exactly $3-[g=\zeta]-\lfloor t/2\rfloor$ of the last fifteen vertices by $Aq=6$ on $F$.

The sum of $d$ over these contacts must be $3\epsilon$ by $Ad$. All pairs in the support of a candidate $x$ must have positive $\rho$. We impose $(H+I)x\le2\mathbf1$. At the three cycle points on the side of $w$ there must be equality. Indeed the remaining common neighbours would have to be members of $F$ of the same sign as the candidate, and these form an independent set.

Finally test positive semidefiniteness on adjoining this column to the 40-point block. With $y=\mathbf1-9x$ restricted to those points, the necessary inequality for invertible $M$ is

```math
28-y^\mathsf T M^{-1} y\ge0 .
```

[The Python check](octad.py) evaluates it by clearing a positive common denominator. For a singular block it instead checks the characteristic polynomial of the augmented matrix as in the [33-point census](README.md#ranks). The code accumulates the covered pairs without asking whether different proposed columns are compatible. A missing pair is sufficient for rejection even with that relaxation.

## Reproduction

Run from this directory with a C++20 compiler supporting signed 128-bit integers and Python 3.12 with `python-flint==0.9.0`. Keep assertions enabled.

```sh
set -eo pipefail
binary=$(mktemp)
trap 'rm -f "$binary"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra octad.cpp -o "$binary"
python3 octad.py patterns | "$binary" | python3 octad.py
```

The counts include labelled repetitions. They are stages of a covering search, with no claim of isomorphism-free enumeration.

| Step | Count |
| --- | ---: |
| Pairs of matching representatives | 4,176 |
| Third-fibre assignments reaching the completed 27-point test | 15,460,286 |
| Passing its signed and total quotas | 3,681,676 |
| Completed 42-point assignments tested by minors | 418,141 |
| Passed to the final test | 3,150 |
| Missing a required witness | 3,150 |
| Surviving | 0 |

Of the 3,150 forwarded blocks, one had a singular 40-point matrix. The check stopped on a missing pair with the third fibre 2,562 times, and on another missing pair involving the cycle 588 times. A separate calculation proposed vectors by numerical elimination and evaluated the quadratic form on rounded integer coordinates. It passed on the same 3,150 blocks plus two additional ones. The missing-pair test excluded all 3,152. The replay above uses only integer and rational arithmetic.

These checks were performed by the author. No independent review or formal verification has taken place.
