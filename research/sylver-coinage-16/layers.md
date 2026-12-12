# Eight odd residues and a contradiction in boundedly many rounds

Continue the [finite-memory argument](memory.md). We have used at most four rounds. From now on, each input we use is odd and sufficiently large, and each reply is odd and differs from its input by at most a fixed $D$. A single pair gives a P-position over $S=\langle16\rangle$, and one may either keep that pair or restart at $S$ in the resulting state. Restarts are comparisons between available states, not moves in the original game. We always charge the round used.

**Uniqueness in a column.** For a fixed odd move $a$, at most one other move $b$ in any one residue class modulo 16 can form such a pair with $a$. Otherwise from the pair with the larger $b$ we can play the smaller one and obtain the other P-position. The smaller one is legal since neither member of a pair generates the other over $S$.

## Testing parity in a wide interval

A column means one of the eight odd residue classes modulo 16. Once a number is generated, every larger number of its column is generated. Suppose that throughout an interval of length proportional to a large parameter $x$, a fixed odd number of columns remain unfilled. Suppose also that when we add odd numbers from its interior, no sum involving a new number and at least two odd summands besides it can land in the interval. All even generators initially present here are multiples of 16, with other evens formed only by summing odd generators.

Such a situation is impossible with four rounds left. Play an odd number of any unfilled column in the interior. The reply must be in another unfilled column, by the bound $D$ and incomparability of the two moves over $S$. At the next input take a number farther up the interval, above both, so both columns have been filled and no others have been affected there. Continue until a single column remains. There is no legal reply to the next input satisfying the requirements. There is room for all these choices since $D$ is fixed and the inputs can be spaced by more than $2D+32$ with the same margin from the endpoints.

## The first numbers in the columns

Take any pair and write its members in increasing order as $x,y=x+d$, with $0<d\le D$. Scale the residue labels by the inverse of $x$ modulo 16. Thus $x$ has label 1 and $y$ has label $s\ne1$. In a column that first occurs with $h$ odd summands, the least element is

```math
hx+jd,\qquad 0\le j\le h,\qquad
\text{label}\equiv h+(s-1)j\pmod{16},
```

where $j$ is the least index giving that label at that $h$. Indeed, a larger number of summands cannot improve the value, for $x$ sufficiently large compared to $D$. Call these columns layer $h$. All first layers are $(1,0),(s,1)$, with entries denoting (label, index). Here are the later layers.

| $s$ | Layer 3 | Layer 5 | Layer 7 |
| --- | --- | --- | --- |
| 3 | (5,1), (7,2), (9,3) | (11,3), (13,4), (15,5) | — |
| 5 | (3,0), (7,1), (11,2), (15,3) | (9,1), (13,2) | — |
| 7 | (3,0), (9,1), (15,2), (5,3) | (11,1), (13,4) | — |
| 9 | (3,0), (11,1) | (5,0), (13,1) | (7,0), (15,1) |
| 11 | (3,0), (13,1), (7,2) | (5,0), (15,1), (9,2) | — |
| 13 | (3,0), (15,1), (11,2), (7,3) | (5,0), (9,3) | — |
| 15 | (3,0), (13,3) | (5,0), (11,5) | (7,0), (9,7) |

For $s=3,11$ there are three unfilled columns between $3.5x$ and $4x$. The parity test rules these rows out. All layers in all other rows have even size.

Consider an input $a$ just below a threshold of layer $h$, in its column, specifically $a=hx+jd-16$. It is legal. Its reply $b$ must be in **another column of that same layer**. Earlier layers are already filled at these heights. If it is in a later layer, then in the interval from $(h+1/4)x$ to $(h+1/2)x$ the original pair has filled an even number of columns and the two new moves fill just one more. Indeed $a$ adds nothing there, and a sum involving either new move and at least two other odd summands lies above that interval. The parity test gives a contradiction.

There is a useful stronger form for layer 1. We may take **any** input $a\ge 0.4x$ below the first threshold of its own column, in either of the two first columns. Its reply is forced into the other first column, below that threshold. The same proof uses the interval from $1.05x$ to $1.10x$. Even three copies of the smaller of $a,b$ exceed the upper endpoint for sufficiently large $x$.

## Moving the two thresholds down

Given the pair $x,y$ as above, we can obtain another pair with upper member **any** $a=y-16m\ge0.4x$ for $m\ge1$, lower member congruent to $x$ and difference at least $d$. This costs one transition, with a few more rounds needed for the comparisons.

Indeed, from the state immediately after the pair, consider separately the inputs $a_m=y-16m$ in this range. The replies $b_m$ are all below $x$ in its column. They strictly decrease with $m$. To see this, take $n<m$. Restart at $S$ with the state giving $a_n,b_n$ and keep this pair. The smaller input $a_m$ is legal there and falls under the stronger layer 1 test, since

```math
a_m\ge0.4x\ge0.4\min(a_n,b_n).
```

Its reply must be in the column of $b_n$ and below $b_n$. That reply also forms a P-pair with $a_m$ over $S$ alone by restarting just before the input. Uniqueness in a column forces the reply to be $b_m$. Thus $b_m\le x-16m$, proving the assertion. We can restart with any chosen pair $b_m,a_m$.

## Moving to higher layers

Let $r$ be the actual residue of the lower member modulo 16, so the upper residue is $sr$. In a selected layer take the column with the largest index $j$ and play its threshold minus 16. The reply is in another column of the layer, hence no larger than its own threshold minus 16. Consequently the new pair has the input as its upper member, and its difference is at least the index difference times $d$. The [layer table](#the-first-numbers-in-the-columns) gives the following possibilities, writing each as (new lower residue, new ratio, minimum factor on the difference).

| $s$ | Layer used | Possible transitions |
| --- | --- | --- |
| 5 | 3 | $(3r,5,3)$, $(7r,9,2)$, $(11r,13,1)$ |
| 7 | 5 | $(11r,7,3)$ |
| 9 | 3 | $(3r,9,1)$ |
| 13 | 5 | $(5r,5,3)$ |
| 15 | 7 | $(7r,15,7)$ |

Use the new pair over $S$ alone and repeat. Within 20 transitions there are two pairs, earlier and later, with one of the following relations.

* The ordered residues agree and the later difference is strictly larger.
* The ordered residues are reversed.

Indeed 7 and 15 as ratios persist and their lower residues return within four steps, increasing the difference. With ratio 9, two steps multiply both residues by 9, interchanging them. From ratio 13 we pass to 5 in one step. Each visit to 5 either goes to 9 or returns to 5 in one or two steps with a strictly increased difference. After at most eight returns to 5 a lower residue has repeated. This also bounds a path entering 9 before the repetition, allowing the initial transition from 13 and two final steps at 9.

## Comparing the two sizes

Each higher-layer step multiplies the smaller member by a factor between 2 and 8, once the starting input is sufficiently large. Denote the earlier pair above by $u<v$. The later lower member is larger than $v$ and at most $2^{60}u$. In the agreeing case target $v$, and in the reversed case target $u$. In both cases the target is congruent to the later upper member.

Apply the downward construction to the later pair. While the target is less than $0.4$ times the current lower member, choose the new upper member of the prescribed residue just at or below half the current lower member. This is above the target and at least $0.4$ times the current lower member. The current lower member at least halves at each step. Within 60 steps the target is in range, and one more downward step reaches it exactly. All numbers used remain arbitrarily large by starting large, since the lower member stays within $D$ of its upper member.

The resulting pair shares the target with $u,v$ and has its other member in the prescribed column. In the agreeing case that member is smaller than $u$ by the strict increase in difference. In the reversed case it is below $u$ whereas the original partner was $v$. Both contradict uniqueness in a column.

The count is at most four preliminary rounds, one first odd pair, 20 upward steps and 61 downward steps. A comparison may require two further transitions and four rounds to test parity. These are alternative continuations from the state being tested. Even adding all six to the longest path gives 92 rounds. Thus 100 suffice, completing the [theorem](memory.md).

[The arithmetic check](check_layers.py) independently generates the layers and checks every branch of the higher-layer transition argument. The proof does not require a search for any game outcome.
