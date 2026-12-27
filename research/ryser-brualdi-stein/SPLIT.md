# Splitting a counterexample into smaller Latin arrays

A partial Latin array has some cells filled with symbols and no repeated symbol in a row or column. A matching is a set of filled cells using no label twice among rows, columns or symbols.

For $h\ge0$, consider a partial Latin array on $h+1$ rows, $h+2$ columns and $h$ symbols. Require both conditions below.

1. There is a matching of size $h$.
2. For **every** such matching, both cells in its unused row and two unused columns are filled.

Call such an array closed. An empty array at $h=0$ fails the second condition. We do not require a completion to a Latin square. Nor does the second condition apply just to the matchings accessible by a particular sequence of swaps.

## Two arrays

**Theorem.** Suppose a Latin square has maximum matching size $m$ and order at least $m+2$. Then there are two closed arrays with parameters $h,k$ satisfying
$$
h+k\le m.
$$
Each row and each column in either array can be left unused in some matching of that array's full size.

**Proof.** Regard the square as triples in classes $A,B,C$. Every pair of labels in different classes has a unique third label. Fix a maximum matching $M$. Start two disjoint sets of labels, called left and right.

| Set | Labels in $A$ | Labels in $B$ | Labels in $C$ |
| --- | --- | --- | --- |
| Left | Two unused | One unused | None |
| Right | None | One other unused | Two unused |

Allow further unused labels to stay outside both sets throughout. We will assign some of the original triples of $M$ to the left or the right, adding all three labels of a triple to that set. No triple is assigned twice. All labels of triples still unassigned are disjoint from both sets.

After $h$ triples have been assigned to the left, take the rows there from $B$, the columns from $A$ and the symbols from $C$. Use all triples of the square lying wholly in the left set. This gives a partial Latin array on $h+1$ rows, $h+2$ columns and $h$ symbols. The $h$ assigned original triples form a matching of size $h$. On the right do the same with $A$ and $C$ interchanged and parameter $k$. The following property holds initially and will be maintained.

* Each row and each column in either array can be left unused in some matching of its full size. The matching can depend on the label.

If the left array fails condition 2, choose a witnessing matching of size $h$ and an empty cell on its unused row and an unused column. In the full square these two labels have an output $c$ in $C$. This output is outside the left set since the cell is empty there.

It cannot belong to the right set. Indeed $C$ supplies the columns on the right. Choose a size-$`k`$ right matching avoiding $c$. Combine the two chosen matchings with all $m-h-k$ still unassigned original triples. They are pairwise disjoint by the label sets, and the new cell would enlarge this matching of size $m$. The same contradiction rules out a label $c$ unused by $M$ and outside both sets, using any full right matching.

Consequently $c$ belongs to a still unassigned original triple $e$. Assign $e$ to the left. All previously available omissions on the left remain possible by adjoining $e$ to the corresponding matching. Both the new row and the new column can be omitted by adjoining the chosen cell instead to the witnessing matching. It has symbol $c$ and uses only old row and column labels. This maintains the property.

A failure on the right is handled by interchanging $A$ and $C$. Each step consumes a different original triple, so after at most $m$ steps both arrays satisfy condition 2. This proves the theorem.

## Consequences

If closed arrays are impossible for every $h$ less than $H$, a counterexample must have $m\ge2H$ and order at least $2H+2$. This deduction does not use any smaller-order theorem on Latin squares or arrays.

The same argument has a three-array version when the order is at least $m+3$. Give the first array a free row in $A$ and two free columns in $B$, the second a free row in $B$ and two free columns in $C$, and the third a free row in $C$ and two free columns in $A$. Use disjoint initial labels. In each array take the remaining class as symbols. A proposed new symbol in another array is a row or a column there, so one can choose a matching avoiding that label. The third array can use its original triples. The proof therefore produces three closed arrays whose parameters sum to at most $m$. In particular $m\ge3H$ under the same hypothesis.

This is a reduction for the all-orders question at https://github.com/1337isnot1337/solved-conjectures/issues/2443 . Its key extra freedom comes from rearranging the two matchings independently. A cycle of individual moves alone need not make an array closed.
