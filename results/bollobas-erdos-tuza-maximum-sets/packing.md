# Two labels for almost all requested points

This is the packing estimate for the first layer of the [construction](proof.md). Decimal exponents are exact. Round parameters up, except for $H$ which is rounded down. Set

```math
 H=N^{0.54},\quad D=N^{0.22},\quad G=N^{0.56},
 \quad R=N^{0.435},\quad U=N^{0.322}.
```

There are $N$ points and $G$ groups. Each group has two separate alphabets of $R$ symbols. The identity of a symbol includes its group and its alphabet.

**Lemma.** For all sufficiently large $N$ there exist $D$ records for each point. A record specifies a group and one symbol of each of its two alphabets. A symbol's support is the set of points having that symbol in at least one record. The following hold.

1. No group has more than $N^{0.68}$ records.
2. Given any set $T$ of at most $H$ points and any set of at most $H$ forbidden groups, one can pick one record for each of all but fewer than $U$ points of $T$. The picked groups are distinct and allowed. In each picked record for $x$, the two supports intersect in exactly $`\{x\}`$, and their union meets $T$ only in $x$. The unions for different picked records are disjoint.

The supports always use the entire record system, including records in forbidden groups.

## Proof

Choose each of the $ND$ records independently and uniformly from the $GR^2$ possibilities. With probability tending to one the following size bounds all hold.

* Each group has at most $N^{0.68}$ records. The mean is $ND/G=O(N^{0.66})$.
* Each symbol belongs to at most $N^{0.228}$ records. The mean is $ND/(GR)=O(N^{0.225})$.
* Each point has at most ten records in any one group. The failure probability is at most $NG\binom D{11}G^{-11}=o(1)$.

The first two assertions follow by the binomial upper tail and a union bound.

Take any maximal partial selection obeying all the requirements in part 2 except the number covered. If it leaves $U$ or more points, choose $W$ of size $U$ among them. We bound this possibility simultaneously for all the input sets and partial selections.

Specify $T,W$, the at most $2H$ forbidden or already used groups, and the at most $2H$ picked symbols. This costs $\exp(O(H\log N))$ possibilities. Expose all records outside $W$. We may discard exposures violating a size bound above, as well as those for which a specified picked symbol has no occurrence. In an actual witness none of the picked symbols occurs on $W$, since $W\subseteq T$ and the prescribed unions avoid other points of $T$. Thus the exposed supports of the picked symbols are their full supports in any such witness. Let $F$ be the union of those exposed supports together with $T\setminus W$. We have

```math
 |F|\le 2H N^{0.228}+H=O(N^{0.768}).
```

Consider one fresh record of $W$. Call it bad from the exposure if any of the following happens.

* Its group is forbidden or used. This has probability at most $2H/G$.
* One of its symbols occurs on $F$. The probability is at most $2|F|D/(GR)=O(N^{-0.007})$.
* Its two symbols occur on a common exposed point, possibly in different records there. For each exposed point and group with $a$ records there are at most $a^2\le10a$ offending pairs. The probability is therefore at most $10ND/(GR^2)=O(N^{-0.21})$.

Together the probability is $O(N^{-0.007})$. The $M=UD$ tests for badness from the exposure are independent.

If a record is good from the exposure and neither of its symbols occurs in any other record of $W$, we can add it to the partial selection. Indeed its support union meets $W$ just at its owner, misses $F$, and has no second common point of the two supports. Thus either at least $M/2$ records are bad from the exposure, or at least $M/2$ have a symbol repeated within $W$.

In the latter case reveal the $M$ records in any fixed order. A symbol appearing $a\ge2$ times accounts for $a-1\ge a/2$ occurrences after its first. Counting both alphabets and allowing two such occurrences per record gives at least $M/8$ records repeating a symbol seen earlier. The conditional probability of a repeat at any step is at most $2M/(GR)$. This gives the following upper bound for the two alternatives together, using a union bound over index subsets in each case.

```math
 2^M\big(O(N^{-0.007})\big)^{M/2}
   +2^M\left(\frac{2M}{GR}\right)^{M/8}
   =\exp(-\Omega(M\log N)).
```

Since $M\ge N^{0.542}$, this beats the cost of specifying the sets and symbols. The size bounds and the required packing property therefore hold simultaneously with probability tending to one. $\square$
