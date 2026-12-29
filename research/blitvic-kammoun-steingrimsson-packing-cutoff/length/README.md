# The exact cutoff for strides at most three

[Issue 883](https://github.com/1337isnot1337/solved-conjectures/issues/883)
· [Transfer tests for unbounded strides](TRANSFER.md)
· [Published lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blitvic-kammoun-steingrimsson-packing-cutoff/PROOF.md)
· 12 December 2026

**Partial answer to [Blitvić, Kammoun and Steingrímsson, Part I,
Section 7, item 8](https://arxiv.org/pdf/2610.29846v1#page=48).**
For a pattern $`\pi`$ of length $`k`$ and admissible overlap
$`1\le m\lt k`$, its stride is $`d=k-m`$. Admissibility means that
the prefix and suffix of length $`m`$ have the same relative order.
Write $`N(j)`$ for the number of permutations of length
$`k+(j-1)d`$ with the prescribed pattern at starts
$`1,1+d,\ldots,1+(j-1)d`$. Additional occurrences are allowed.

**Theorem.** Among all such pairs with $`k\le K`$ and $`d\le3`$,
the least positive number of **initial counts** determining the
whole sequence is

```math
B(K)=
\begin{cases}
1&K=2,
\\ 2&3\le K\le4,
\\ \max(3,\lceil K/3\rceil)&K\ge5 .
\end{cases}
```

The two lengths, two strides and two overlaps may differ.
For every $`K\ge7`$ the lower bound already holds at the single
length $`K`$ and stride three. In particular the length-$`3L+1`$
examples in the [earlier proof](../PROOF.md) attain the sharp
bound for this class. The upper bound for arbitrary strides is open.

## Tracks

Use the linear-extension model of Part I, Theorem 5.3. Each window
orders all its positions by the pattern values. The value order of a
permutation is a linear extension of these constraints and conversely
each linear extension assigns the values uniquely.

First assume $`k\ge2d`$. Partition positions by their residues modulo
$`d`$, calling the lists in increasing physical order **tracks**.
A track with $`a`$ positions per window is
$`A_1,\ldots,A_{a+j-1}`$ in the host, and window $`i`$ sees
$`A_i,\ldots,A_{i+a-1}`$. All track lengths per window are at least
two and differ by at most one. Each track is an increasing or a
decreasing chain in value order, because the comparisons of successive
positions in it agree under window translation.

Here are two facts about a pair of tracks $`A,B`$ of window lengths
$`a,b`$.

**Opposite directions.** If they have opposite directions, all letters of one precede all
letters of the other. Indeed, in a single window the matrix of
comparisons $`A_i\lt B_r`$ is monotone in the same direction in
both indices and constant along diagonals by admissibility.
Every adjacent two-by-two square is therefore constant. To pass
to the whole host take the window containing the largest letter
of the lower track and the smallest of the upper one. These
extremes are both in the first or both in the last window.

**Interleaved tracks.** Call a pair **interleaved** if neither lies entirely below the other
in one window. The two directions are then equal. Suppose first
that both increase. There is an integer $`p`$ with
$`1-a\le p\le b-2`$ such that throughout the host

```math
B_r\lt A_i\quad\Longleftrightarrow\quad r\le i+p.
\tag{1}
```

In one window the comparison is constant along diagonals and
monotone across them, giving this threshold and range. Each
comparison along a fixed diagonal present in the base window
translates to the entire host diagonal. Indeed, the possible
indices $`i`$ in the first window for $`r=i+t`$ range from
$`\max(1,1-t)`$ through $`\min(a,b-t)`$. In the host only the upper
end increases, by $`j-1`$. Apply this at $`t=p,p+1`$ and use the
chain order, including when one of the indicated neighbours
would be outside the host. For two decreasing tracks reverse
physical time, which reverses the pattern positions and the
window order without changing the count.

The interleaving graph is the intersection graph of the closed value
intervals from the first to last value of each track in one window.
Its connected components therefore form consecutive groups in value
order. Each component has a single direction. Two successive components
of opposite directions are completely ordered relative to one another
by fact 1. We may cut there and multiply the two counts. Indeed, the
only comparisons needed across the cut within each window are between
the two adjacent components. Every element farther to the left is
below some member of the left component, and similarly on the right.
This makes the whole left side precede the whole right side. In each
remaining group reverse time if needed so that all tracks increase.

## The full list for at most three tracks of length at least two

Let $`C_j=\binom{2j}{j}/(j+1)`$.
When two increasing tracks are ordered $`A\lt B`$ within each
window, the only cross comparisons needed are

```math
A_{a+i-1}\lt B_i,\qquad 1\le i\le j .
\tag{2}
```

Removing the forced first $`a-1`$ and last $`b-1`$ letters gives
two chains of length $`j`$ whose ballot count is $`C_j`$.
With a single track or a complete interleaving graph the whole
order is forced. This covers all pairs of tracks and all cases
with a cut between opposite directions, giving $`1`$ or $`C_j`$.

Three increasing tracks remain. We classify their sequences by
the number of interleaved pairs.

### Two interleaved pairs

Let $`B`$ meet both $`A,C`$, with $`A`$ below $`C`$ in the
pattern. Use (1) with offsets $`p,q`$ for $`A_i,C_i`$ relative
to $`B`$, respectively. Before clipping to the chain ends,
$`A_i`$ is in gap $`i+p`$ of $`B`$, where gap number $`r`$
has $`r`$ letters of $`B`$ before it. Similarly $`C_i`$ is
in gap $`i+q`$. The integers

```math
u=a+p,\qquad v=1+q
```

satisfy $`1\le u\le v\le b-1`$. Indeed, some letter of $`B`$
precedes $`A_a`$, some follows $`C_1`$, and $`A_a\lt C_1`$.
In the host the last gap used by $`A`$ is $`u+j-1`$, and the
first used by $`C`$ is $`v`$. Neither is an exterior gap.
Each common gap contains exactly one letter of each kind. The
only additional constraints needed are
$`A_{a+i-1}\lt C_i`$ for $`1\le i\le j`$.

If $`u=v`$, every common gap is ordered by one of these
constraints. Otherwise all these constraints are automatic because
the two gaps they refer to are strictly ordered. Each common gap
then gives an independent binary choice. Hence the count is one
or

```math
2^{\max(0,j-h)},\qquad h=v-u,\quad 1\le h\le b-2.
\tag{3}
```

In particular its first difference from the constant sequence
in (3) occurs at $`j=h+1\le b-1`$.

### One interleaved pair

By taking the dual value order and reversing time together if needed,
let the interleaved pair lie below a single track $`C`$. Name the
tracks of the pair $`A,B`$ so that $`B_b`$ is last in one window.
Apply (1) with the roles switched, so $`B_r`$ follows the letters
$`A_i`$ with $`i\le r+t`$. Set $`h=b+t-a`$. Then
$`0\le h\le b-2`$, by the last-letter choice and interleaving.

The pair forms a single chain. Its markers $`E_i=B_{b+i-1}`$
must precede $`C_i`$, for $`1\le i\le j`$. In this chain the
rank of $`E_i`$ is

```math
b+i-1+\min(a+i-1+h,a+j-1).
```

Delete the forced prefix before $`E_1`$ and the forced suffix
after $`C_j`$. The first chain now starts at $`E_1`$, ends at
$`E_j`$, and the rank increments between consecutive markers
are $`2`$ for $`i\lt j-h`$ and $`1`$ otherwise. The second
chain is $`C_1,\ldots,C_j`$. Denote this count by $`F_h(j)`$.

It equals $`C_j`$ through $`j=h+1`$. At $`j=h+2`$ there is
exactly one additional letter between $`E_1,E_2`$. Inserting it
immediately before $`E_2`$ injects the ballot orders. An order
beginning with $`E_1`$, the new letter, then $`C_1`$ is outside
this injection. Thus the first difference from $`C_j`$ is at
$`h+2\le b`$. The special case $`h=0`$ starts with $`1,3,12`$.
For the third count the numbers of first-chain letters preceding
$`C_1,C_2,C_3`$ are $`x,y,5`$ with $`1\le x\le y`$ and
$`3\le y\le5`$, giving $`3+4+5`$ choices.

### Three separate tracks in increasing order

Write them as $`A\lt B\lt C`$ in a window, of lengths $`a,b,c`$.
The two sets of comparisons (2) for $`A,B`$ and $`B,C`$ suffice.
After the forced initial and final segments, the first track
has $`j`$ letters, the middle one $`b+j-1`$ and the third
one $`j`$. Thus this count $`H_b(j)`$ depends only on $`b,j`$.

An extension of each adjacent pair fixes the order on both sides
of the middle chain. The first track can use only gaps of $`B`$
numbered from $`0`$ through $`j-1`$, and the third only those
from $`b`$ onward. Consequently $`H_b(j)=C_j^2`$ for $`j\le b`$.
At $`j=b+1`$ there is one common gap, with room for at most one
letter of either kind. On each side $`C_b`$ extensions use it.
For the first side these have the last free letter immediately
before $`B_{b+1}`$, leaving a ballot order of size $`b`$.
The other side is its dual. When both choices use the common gap,
either order in it works, giving

```math
H_b(b+1)=C_{b+1}^2+C_b^2 .
```

This is the count in the [earlier lower bound](../PROOF.md),
now applied to every choice of outside lengths.

## Short tracks

The remaining cases with $`k\lt2d`$ have
$`(k,d)=(3,2),(4,3),(5,3)`$. In increasing order of pattern values,
write `P` for a prefix letter, `S` for a suffix letter, and `.`
for a private letter. The two sets are disjoint. The prefix of the
next window is identified with the suffix of the old one in sorted
order, so the code determines the poset. Interchanging `P` and `S`
reverses time. Reversing the code takes the dual. Up to these
operations the following list is exhaustive.

| Codes | $`N(2)`$ | $`N(3)`$ | Whole sequence when needed |
| --- | --- | --- | --- |
| `P.S`, `P..S`, `PPS.S`, `PP.SS`, `PSS.P` | 1 | 1 | Constant one |
| `PSP.S` | 3 | 12 | $`F_0(j)`$ |
| `PS.`, `PSSP.` | 3 | 15 | Successive ratios $`2j-1`$ |
| `P.S.`, `PPSS.`, `PS.SP` | 4 | 28 | Successive ratios $`3j-2`$ |
| `PS.PS` | 6 | 71 | |
| `PSPS.` | 6 | 81 | |
| `.PS.` | 9 | 234 | |
| `PS..` | 10 | 280 | |

Here are the reasons for the infinite coincidences. In `P.S`
and `P..S` the private chain simply fills the space between
successive identified positions. In `PPS.S` and `PP.SS` the
successive pairs of identified positions form an ordered chain
of pairs, with the single private letter placed in a specified
gap. In `PSS.P` two chains run in opposite directions,
one entirely below the other, with each private letter in a fixed
gap of one chain.

In `PSP.S` two increasing chains have one step and two steps
respectively per window. The end of the first step precedes
the beginning of the second chain's two steps in each window.
Taking the dual and reversing time puts the two-step chain first,
which is precisely the marker description of $`F_0`$.

For `PS.` remove the initial two chain elements. The first
private letter can go in any of the $`2j-1`$ slots of the
remainder, which consists of the shorter packing after its
first element is removed. Equivalently the first element
of the shorter packing is the second element just removed.
In `PSSP.` the first two ranks form an initial forced chain
below the entire second chain and its private letters. Deleting
that chain leaves `SP.`, equivalent to `PS.`.

For `P.S.` the same deletion argument removes the first three
chain elements. The first trailing private letter has $`3j-2`$
slots. In `PPSS.` the initial two-element pair and each
successive pair form a chain of pairs. Each trailing private
letter is after the corresponding next pair. Deleting the first
two pairs leaves, apart from the first trailing letter, the
shorter packing with its initial pair removed, again giving
$`3j-2`$ slots. For `PS.SP` there are two oppositely directed
outer chains. Label them so the order in window $`i`$ is
$`A_i\lt A_{i+1}\lt u_i\lt B_{i+1}\lt B_i`$, with $`u_i`$
private. The first two and last two outer letters are forced.
Between them $`u_1`$ has no constraints on its position among
the $`3(j-1)`$ remaining letters, giving the same ratio.

The finite columns can be reproduced by the [exact checker](check.py).
In detail, for each window record the number of letters already used
in an initial part of a linear extension. At each step add an unused
position next in rank in every window containing it. The empty list
of positions has one history. Sum histories at coincident states,
ending when all ranks are used. This is a finite integer count
directly on the prescribed windows.

## Distinguishing the sequences

For long tracks, the second count separates four groups.

- At one we have the chain and (3) for $`h\ge2`$. The first departure from one
  determines $`h`$.
- At two, (3) for $`h=1`$ has third count four. The other sequences
  are $`C_j`$ and the $`F_h`$ with $`h\ge1`$, with third count at least five. The first
  departure from $`C_j`$ determines $`h`$.
- At three there is only $`F_0`$.
- At four there are the $`H_b`$. The first departure from
  $`C_j^2`$ determines $`b`$.

Each departure in the first two groups occurs by
$`\lceil K/3\rceil`$. To compare two distinct middle lengths
$`b\lt b'`$ in the last group it suffices to see $`b+1\le b'`$.
The short cases add no ambiguity after three counts. In
particular $`H_b(3)`$ is $`25`$ or $`29`$ for $`b\ge2`$,
distinct from $`28`$. Up to length four the second count alone
suffices, by the same table and the one- and two-track cases.
At length two only the constant sequence occurs.

For sharpness, lengths three and four as upper limits admit a chain
and `PS.`, and upper limits five and six admit the two rows with
second count six. For every $`K\ge7`$ take $`d=3`$ and assign
the longest track to $`B`$, so $`b=\lceil K/3\rceil\ge3`$.
Assign the others to $`A,C`$, and standardize the real labels

```math
A_i=i,\qquad B_i=i+a-2+\tfrac12,\qquad C_i=i+a+b .
```

Advancing a window adds one to each label, ensuring admissibility.
The first two tracks interleave since $`A_{a-1}\lt B_1\lt A_a`$.
The last letter of that pair is $`B_b`$. Its offset is $`t=a-2`$,
so the count is $`F_{b-2}(j)`$. For the comparison pattern use
the same tracks, putting all of $`A`$ before all of $`B`$, both
increasing, followed by all of $`C`$ in decreasing order. This is
again admissible. The third track is a forced final chain and
the count is $`C_j`$. The first difference is at $`j=b`$.
This completes the proof.

## Checks and prior work

Run `python3 -I -B check.py` in this directory. The checker enumerates
all pairs of sorted prefix and suffix rank sets. Matching their
successive elements must give the physical tracks, so it keeps
precisely the diagrams with path lengths equal to the track lengths.
Any relabeling of equal-length tracks gives isomorphic window orders.
The count is computed from the actual adjacent rank constraints,
independently of the classification. The checks comprise all 15
short codes up to both symmetries, all 520 admissible diagrams for
strides at most three and lengths at most ten through seven windows,
and both sharpness patterns at each length from seven through thirty.

[He, Theorem 5](https://worldresearchstate.com/research/papers/WRS-P000407/v/1/paper.pdf#page=7) and [Theorem 6](https://worldresearchstate.com/research/papers/WRS-P000407/v/1/paper.pdf#page=8) ([30 November registration](https://api.datacite.org/dois/10.5281/zenodo.24668486))
and [the power-class paper](https://github.com/palvimaki/permutation-power-classes)
give delayed examples and tests against special sequences.
[He’s Theorem 1 on neutral residues](https://worldresearchstate.com/research/papers/WRS-P001110/v/1/paper.pdf#page=2) ([1 December registration](https://api.datacite.org/dois/10.5281/zenodo.24700711))
uses the two-track Catalan order and deletion of oppositely ordered
groups. Zenodo removed both deposits on 18 December. The first paper gives a first disagreement at $`a`$ with length $`3(a+2)`$ and a test against the constant sequence one. The sharp cutoff above compares arbitrary pairs at strides up to three.

The chain comparison method is also related to
[Schubr's rank transport](https://doi.org/10.5281/zenodo.24793270).
The proposed contribution here is the matching upper bound,
including comparisons between arbitrary nonconstant sequences in
this stride range, and sharpness at every large length.

Codex-assisted work for this repository. The [initial search](https://github.com/1337isnot1337/solved-conjectures/issues/883#issuecomment-7649930345)
and the additional search for stride three and overlap $`k-3`$ were
bounded. No independent review or Lean verification.
