# Summing the frequency paths

We keep the notation of the [path estimate](walk.md). Fix a sufficiently large absolute integer $M$ and let
```math
 k_h=(Mh)^4,\quad S_h=\sum_{j=1}^h k_j,\quad
 F_h=(Mh)^3,\quad b_h=k_h-F_h,\quad D_h=S_h+F_h.
```
The [word construction](schedule.md) guarantees the following separation condition. Between consecutive occurrences of each $h$, the sum of $b_j$ over occurrences of letters $j>h$ is at least $D_h$. We prove that for any such word of length $T$ the averaged product in the experiment has norm at most $2^{-T/2}$.

## A decomposition at the local minima

Consider a path from zero to zero as in the path estimate, with group indices $p_t=g(r_t)$. Single steps from group zero to group zero are pieces by themselves. On each remaining excursion split the sequence of group indices into pieces with one peak. Start with a strict increase, follow the nondecreasing part through its highest group $h$, then follow the nonincreasing part up to just before the next strict increase or the end of the excursion. Thus every such piece has a strict descent. At a flat local minimum all flat steps go in the preceding piece. The last state of one piece is the first state of the next.

For a piece from last index $u$ to last index $v$ let $V',Z',B'$ denote the corresponding sums over its steps. Assign the weight
```math
 2^{(V'+u-v+Z'-B')/2}.
```
The correction $u-v$ telescopes. A zero-to-zero single step has weight $2^{(1-b_{c_t})/2}$, at most $1/4$. For a piece with a peak, $Z'\le1$.

## Which steps need to be counted?

Fix the group sequence on a piece of length $L$ with peak $h$, and the starting last index $u$. In any flat run of group $j>0$ only steps with $c_t=j$ can change the last index. At a strict group increase or decrease $c_t$ must be the larger of the two groups. For each run consider the following list of positions, in time order.

* In a rising run below the peak, include the strict entrance into $j$ and all flat steps with letter $j$.
* At the peak include the strict entrance, the flat steps with letter $h$ and the strict departure.
* In a descending run above the terminal group, include the flat steps with letter $j$ and the strict departure from $j$.
* In the terminal run, include only flat steps with letter $j$ if $j>0$. There are no such steps at zero. The starting state has no initial flat steps.

Each list consists of consecutive occurrences of its letter within the indicated run and its included boundaries. Between successive positions of that list the group is $j$, so the intervening higher letters all contribute to $B'$. These open gaps are disjoint. Designate one gap of the peak list as the main gap. It exists even if there are no flat peak steps. Write $e_j$ for the number of all other gaps from lists of group $j$. Separation gives
```math
 B'\ \ge\ D_h+\sum_{j=1}^h e_jD_j.
```

The total increase obeys
```math
 V'+u-v\ \le\ S_h+\sum_{j=1}^h e_j k_j .
```
To see this, stop first at entry into the peak. The increase so far equals the net rise, at most $S_h-u$, plus all drops. Each drop occurred at a flat step in a rising run, bounded by $k_j$ and accounted for by a separate gap. The subsequent increases occur at flat steps. In the peak or a nonterminal descending run each eligible flat step has a gap available, even after reserving one peak gap. In the terminal run the last eligible step has increase at most $v$ since no later step can change the index. All earlier eligible steps there have separate gaps.

For this fixed group sequence we use at most
```math
 \prod_{j=1}^h k_j^{3+e_j}
```
choices of last indices. Each run needs at most one initial choice and one new choice per eligible flat step, with no choice needed for the initial state of the piece. For the terminal run one more choice than the number of its gaps may be needed in addition to its initial choice. That group has at most one earlier rising run. This accounts for the exponent three.

## A uniform bound on continuation weights

Set
```math
 E=B'-D_h-\sum_{j=1}^h e_jD_j\ge0 .
```
Since $D_j-k_j\ge F_j\ge 2\log k_j$ for large $M$, summing all weights for this fixed group sequence costs at most
```math
 2^{(1-F_h-E)/2} k_h^{3h}.
```

We also need decay when the piece is very long. Every word on letters at most $h$ with the separation condition has length at most $2 S_h^2$ by the [local length bound](schedule.md). Each occurrence above $h$ contributes at least one to $B'$. On cutting at those occurrences we obtain
```math
 L\le (B'+1)(2 S_h^2+1).
```
For the next estimate keep more of the discount for the extra gaps. If $j=1$ we have $D_j-k_j=F_j$, and otherwise $S_{j-1}$ adds to the slack. For all $j\le h$ and large $M$,
```math
 D_j-k_j-2\log k_j\ \ge\ \frac{D_j}{4Mh}.
```
Indeed $D_j-k_j\ge F_j=k_j/(Mj)$, so $D_j-k_j\ge D_j/(Mj+1)$, and the subtraction costs at most half. Consequently the sum for the fixed group sequence is at most
```math
 2^{(1-F_h)/2} k_h^{3h}\, 2^{-(B'-D_h)/(8Mh)} .
```
There are at most $(L+2)^{2h+4}$ possible group sequences for a specified start, length and height, by recording the run lengths on either side of the peak and the peak length.

For completeness these bounds are summable uniformly in the word. Put $Q=Mh$, so $S_h\le Q^5$ and $D_h\le2Q^5$. For $L\le Q^{20}$ the number of lengths, the run count and $k_h^{3h}$ together have logarithm $O((h+1)\log Q)$. For $L>Q^{20}$ we have $B'-D_h\ge L/(6Q^{10})$ for sufficiently large $M$. In that range
```math
 (2h+4)\log(L+2)+3h\log k_h\le L/(96Q^{11})
```
by monotonicity of $\log(L+2)/L$ and the estimate at $Q^{20}$. Thus the remaining length sum is bounded by a geometric sum of order $O(Q^{11})$, times $2^{(1-F_h)/2}$. As $F_h=Q^3$, the total for height $h$ is at most $2^{-Q^3/4}$ for sufficiently large absolute $M$. The sum over all positive heights is below $1/4$.

For any starting time and current last index, the total weight of possible next pieces is therefore at most one. By induction on the remaining length, all concatenations filling that length have total weight at most one, allowing even those that do not give the chosen canonical decomposition. Since every actual path has such a decomposition with telescoping weights, the path estimate proves the claimed operator bound.
