# Which proper colorings of the complete bipartite host force a rainbow rectangle?

OpenAI Codex and Cinna Davis · 27 December 2026

## The question and answer

Cho, Cummings, Defant and Sonneborn ask at the start of [Section 3, page 6](https://arxiv.org/pdf/1412.3066v3#page=6) of [*Anti-Ramsey theory on complete bipartite graphs*](https://doi.org/10.1016/j.akcej.2019.08.010) for which positive integers $m$ every proper edge-coloring of $`K_{m,2m}`$ contains a rainbow $`K_{2,m}`$. Proper means that edges sharing a vertex differ in color. The number of colors is unrestricted.

**Theorem.** The property holds exactly for $m=1,2,3$. For every $`m\ge4`$ there is an avoiding coloring using exactly $2m$ colors, the minimum possible for a proper coloring of this host.

Represent a coloring by an $m$ by $2m$ array. Properness means that each row and each column has distinct entries. A rainbow copy is either two rows and $m$ columns or all $m$ rows and two columns, with the $2m$ selected entries distinct. In particular the second orientation is excluded exactly when any two columns have a symbol in common.

## Why the small widths work

The case $m=1$ is immediate. The cases $m=2,3$ are due to Cho, Cummings, Defant and Sonneborn, Theorems 2.1 and 3.1. Here is a short way to see both.

For any two rows, draw one edge on the symbols per column, joining its two entries. This loopless multigraph has maximum degree two, so it is a union of paths and cycles, allowing a parallel pair. Distinct columns giving a matching of size $m$ provide the first orientation. Every component with edges has matching number at least one third its number of edges, with equality only for a triangle. This proves the claim for four columns.

For six columns, if no pair of rows works, each pair graph consists of two triangles after ignoring isolated vertices. In particular the three rows use the same six symbols. Divide them into triples $P,Q$ according to the two triangles of the first two rows. Three columns start with two symbols in $P$ and three start with two in $Q$. If the third entry stays in the same triple in one column, it also does so in a column of the other group, by counting the three occurrences of each triple in the last row. These columns give the second orientation. Otherwise the first and third rows give a bipartite pair graph, contrary to its two triangles.

## Construction for every even $`m\ge4`$ and odd $`m\ge7`$

The idea is to reserve a small set of rows and columns. Two ordinary rows have an odd set of symbols confined to whole columns. Two reserved rows have the same obstruction on a different set. For a pair consisting of one row of each kind, three entries in one row and their partners in the other form a triangle on the symbols.

Set $t=1$ for even $m$ and $t=2$ for odd $m$, and put $p=m-t$. Then $p$ is odd and $`p\ge 2t`$. Use indices in the cyclic group $`\mathbb Z/p\mathbb Z`$ for the $p$ ordinary rows $`O_x`$, two groups of columns $`L_i,R_j`$ and two disjoint sets of symbols $`A_i,B_j`$. Also take

* $t$ more rows $`S_s`$ for $`0\le s<t`$,
* $2t$ more columns $`E_h`$ for $`0\le h<2t`$,
* $2t$ more symbols $`D_h`$ indexed by the same integers.

This gives $m$ rows, $2m$ columns and $2m$ symbols. A small index appearing in a cyclic subscript is read modulo $p$.

In row $`O_x`$ put
```math
L_i=A_{x+i},\qquad E_h=B_{x+h},\qquad
R_j=\begin{cases}
D_h & \text{if }j=2x+h\text{ for some }0\le h<2t,
\\ B_{j-x} & \text{otherwise}.
\end{cases}
```
The index $h$ is unique when it exists. In row $`S_s`$ put
```math
L_i=B_{i+s},\qquad R_j=A_{j-s},\qquad E_h=D_{\sigma_s(h)}.
```
For $t=1$ use the identity for $`\sigma_0`$. For $t=2$ use the transpositions $`\sigma_0=(0\ 1)`$ and $`\sigma_1=(2\ 3)`$ on four letters. In particular every $`\sigma_s`$ has a fixed point, and at each $h$ the values for different $s$ are distinct.

**Properness.** In an ordinary row, the replacements in the $R$ columns move precisely the symbols $`B_{x+h}`$ to the $E$ columns. Thus every row lists every symbol once. Each $`L_i`$ has all $A$ symbols and distinct $B$ symbols. Each $`E_h`$ has all $B$ symbols and distinct $D$ symbols. In $`R_j`$ each $`D_h`$ occurs exactly once since doubling is invertible modulo $p$. The remaining ordinary entries are distinct $B$ symbols and the other entries are distinct $A$ symbols.

**Two rows.** In a rainbow rectangle on two rows and $m$ columns, every symbol would occur exactly once. For two ordinary rows all occurrences of $A$ are in the $L$ columns, each contributing two such entries. They cannot give the odd number $p$. For two rows of the form $`S_s`$ the same argument applies to the $R$ columns.

For rows $`O_x,S_s`$ choose a fixed point $h$ of $`\sigma_s`$. The three columns $`E_h,L_{x+h-s},R_{2x+h}`$ have the following entries.
```math
\begin{array}{c|ccc}
 & E_h & L_{x+h-s} & R_{2x+h}\\ \hline
O_x & B_{x+h} & A_{2x+h-s} & D_h
\\ S_s & D_h & B_{x+h} & A_{2x+h-s}
\end{array}
```
Each of these three symbols is used once in each row here. No other column in these rows contains any of them. Selecting whole columns cannot give them all exactly once.

**Two columns.** Two $L$ columns share all $A$ symbols. Two $E$ columns share all $B$ symbols. Two $R$ columns share all $D$ symbols. An $L$ column meets an $R$ column in an $A$ symbol and an $E$ column in a $B$ symbol. An $R$ column meets an $E$ column in a $D$ symbol. This excludes the other orientation.

## Five rows

For $m=5$ take the following array. Each digit is one symbol.
```math
\begin{array}{c|ccccc|ccccc}
S_0&0&6&7&8&9&5&1&2&3&4
\\ S_1&8&2&5&6&7&4&0&1&9&3
\\ O_2&2&3&4&0&1&7&8&9&5&6
\\ O_3&3&4&0&1&2&8&9&5&6&7
\\ O_4&4&0&1&2&3&9&5&6&7&8
\end{array}
```
Each row contains all ten symbols and the entries in each column are distinct. Call $`0,\ldots,4`$ low and $`5,\ldots,9`$ high. Two left columns share a low symbol, since each has at least three. Two right columns similarly share a high symbol. Each of the first two left columns contains every low symbol except 1, and each right column contains a low symbol other than 1. Each of the three remaining left columns contains two high symbols whose difference is $`\pm2`$ modulo five. The high symbols missing in any right column are contained in a consecutive pair modulo five. So every left column meets every right column.

For two rows, the permutation mapping the entries of the first to those of the second in corresponding columns must have only even cycles if five whole columns cover all ten symbols once. Indeed the available pairs are consecutive pairs on its cycles. Two ordinary rows already fail by parity of the five low symbols. For $`S_0,S_1`$ the permutation is
```math
(0\ 8\ 6\ 2\ 1)(7\ 5\ 4\ 3\ 9).
```

For clarity, index each half of the columns from 0 through 4. Write $`A_i=i`$ and $`B_i=5+i`$ using representatives modulo five. Fix $s=0$ or $1$ and set $h=2s$. Pair left column $i$ with right column $i+h$. In $`O_x`$ their entries are $`A_{x+i},B_{x+i+h}`$. In $`S_s`$ they are $`A_{s+i},B_{s+i+h}`$ with positions interchanged except when $i=s$. Give both $`A_j`$ and $`B_{j+h}`$ index $j$. The permutation from $`O_x`$ to $`S_s`$ advances the index by $`s-x\ne0`$ modulo five, switching between the two symbol sets at four of the five indices. After five steps the index and the symbol set both return, and the index cannot return earlier. Thus the permutation has two cycles of length five. This excludes the last possible rainbow rectangles.

## Relation to previous work

The ternary vector-space construction of [Gilboa and Hefetz, pages 11–12](https://arxiv.org/pdf/1507.07381#page=11) already gives negative instances by restriction whenever a power of three is at least $2m$ and less than $3m$. The odd-cycle test also appears in [Lopez’s work on balanced complete graphs](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/paper.tex#L999-L1008), where some of the symmetric squares give proper-coloring examples by taking a subset of their rows. The construction above treats the entire range and checks both orientations. The classification concerns the specified proper bipartite host. It leaves the balanced complete-graph problem [Erdős 811](https://www.erdosproblems.com/811) open.
