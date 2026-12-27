# Reassigning cells without losing symbols

For [the all-orders near-transversal question](https://github.com/1337isnot1337/solved-conjectures/issues/2443), let $M$ be a maximum partial transversal of size $m$ in a Latin square of order $n$. Write $S$ for its symbols and $`d=n-m`$. We give two exchange arguments. They describe the shape of maximum selections and do not rule out $`d\ge2`$.

## Two prescribed extra rows and columns

**Theorem 1.** If $`d\ge2`$, adjoin any two unused rows and any two unused columns to the rows and columns of $M$. In this $(m+2)$-square rectangle there is a diagonal with symbol set **exactly** $S$ on which two symbols occur twice and the others once. It may be obtained by first completing $M$ to a diagonal, then using at most $m-1$ transpositions of columns, all involving the same row. Either one of the two extra rows may serve as that row.

Here a diagonal uses each row and column of the rectangle exactly once. One copy of each distinct symbol on any diagonal forms a partial transversal. In particular, any diagonal containing $S$ uses only symbols of $S$, by maximal size.

**Proof.** Pair the two new rows with the two new columns in either order. If the two new entries have distinct symbols we are done. Otherwise their common symbol occurs three times, and every other symbol occurs once. Let $i$ be the chosen extra row.

In such a diagonal, exchange the columns of row $i$ and another row carrying its tripled symbol. This leaves at least one copy of that symbol. The two new symbols therefore belong to $S$, and neither equals the tripled symbol by row uniqueness. If they differ, each now occurs twice, as desired. If they agree, that symbol is now tripled, and again row $i$ carries it.

After each exchange with equal new symbols, choose as the next partner the row that carried the new symbol **before** that exchange. It existed and was unique since that symbol occurred once. The columns successively visited by row $i$ are all different until the process stops. Indeed suppose it has visited distinct columns $`c_0,\ldots,c_j`$ so far using only equal-output exchanges. Their entries in row $i$ are distinct symbols $`s_0,\ldots,s_j`$ of $S$. Just before the last exchange, all the diagonal positions in the earlier columns carried members of $`\{s_0,\ldots,s_{j-1}\}`$, since each earlier exchange wrote the corresponding new symbol in both positions. The incoming column $c_j$ then carried $s_{j-1}$. Thus the old occurrence of $s_j$ lay outside all the visited columns. That column is the next one visited by $i$.

The first exchange also visits a new column. All visits give distinct members of $S$ in row $i$, even on the terminating exchange, so there can be at most $m-1$ exchanges. The process cannot stop with a tripled symbol since there would be a next partner. This proves the theorem.

The argument is local to the rectangle. It only uses the absence of a diagonal carrying $S$ and an additional symbol there. An equivalent formulation is that one can reassign the positions of $M$ within this rectangle, keeping its symbols, so that the two remaining row and column slots can be paired with different symbols.

## Moving repeated labels from one side to the other

An assignment now means one cell per row of the original square, with no restriction on its columns or symbols. Its cost is the number of unordered pairs of selected cells sharing a column or a symbol. Thus multiplicity $t$ on one label costs $`\binom t2`$.

**Theorem 2.** The minimum cost is $d$. Every minimum assignment has disjoint conflicting pairs. If $p$ of the pairs share a column and $q$ share a symbol, then $p+q=d$. Whenever $`q\gt0`$, one may choose **any** missing symbol and insert it, replacing the split $(p,q)$ by $(p+1,q-1)$ in at most two single-row changes through minimum assignments. No other missing symbol changes in this process, and the set of repeated columns grows by inclusion. The symmetric statement holds on interchanging columns and symbols.

**Proof of the minimum.** Discarding a cell from each conflict leaves a partial transversal of size at least $n$ minus the cost. Thus the cost is at least $d$.

To extend $M$ to an assignment of cost $d$, fill its unused rows one at a time. Each unused row offers $d$ cells on the missing columns and $d$ with the missing symbols of $M$. The lists are disjoint since $M$ cannot grow by one cell. Each offered cell conflicts with exactly one member of $M$. Their column and symbol labels are pairwise distinct within this row. Every earlier added cell excludes at most two choices, so some choice remains even in the last unused row. In the resulting assignment no two added cells conflict. The total cost is $d$. In any minimum assignment two conflicts sharing a selected cell would allow discarding that one cell for both and then at most one per other conflict. This would leave more than $m$ cells in a partial transversal, impossible. In particular every multiplicity is at most two and no cell has both labels repeated.

**Proof of the transfer.** There are exactly $p$ missing columns and $q$ missing symbols. Fix a missing symbol $a$. Let $R$ be the $2q$ rows currently carrying repeated symbols, and let $P$ be the $p$ repeated columns. For each row $i$ write $c(i)$ for the column of $a$ in that row. These columns are distinct.

For any $`i\in R`$, changing its choice to $a$ releases one conflict. The column $c(i)$ cannot be missing, since that would lower the cost. If it is a singleton, the change gives exactly the desired transfer. So assume $`c(i)\in P`$ for all $`i\in R`$.

Fix one $`i\in R`$. In its $p$ missing columns there is no missing symbol, again by minimality. Its current symbol does not occur there. At most $q-1$ of those columns therefore hold repeated symbols. At least $p-q+1$ hold distinct singleton symbols. For each such symbol $b$, let $j_b$ be the row currently carrying $b$. These rows are distinct and outside $R$.

Moving row $i$ to the indicated missing column with symbol $b$ replaces a symbol conflict by another. This preserves minimum cost, keeps the set $P$ unchanged, and leaves $a$ missing. Row $j_b$ now carries a repeated symbol. At least one of the $c(j_b)$ lies outside $P$, since otherwise $P$ would contain at least $`2q+(p-q+1)\gt p`$ distinct columns. Make the first move for that $b$. Changing row $j_b$ to $a$ now succeeds in one step by the preceding argument. The missing symbols other than $a$ stay missing and no new symbol is lost. This proves the transfer.

As a consequence, from an arbitrary minimum assignment at most $2p$ changes suffice for a diagonal with $m$ distinct symbols, each occurring at most twice, keeping every originally missing symbol absent. The bound is symmetric for an assignment using each symbol exactly once.
