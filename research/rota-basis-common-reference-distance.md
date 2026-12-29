# Rota's basis conjecture near a common reference basis

**Few exceptional rows.** [Scott Schubr’s block reduction](https://zenodo.org/records/25646370/files/rotas_basis_conjecture_with_two_exceptional_bases_ed7.pdf#page=1) permits two arbitrary exceptional bases, three when $`n\ne5`$, and four when $`4\mid n`$, with all other bases copies of a common basis. Combining it with Uyar’s rank-five theorem removes the exception for three rows. Here the sum of exchange distances is bounded by $`n`$, so more rows can differ by small amounts.

**Status.** Restricted structural theorem on Rota's basis conjecture, for arbitrary matroids, not an unrestricted resolution. Direct written audit only; no independent review, formal verification, or priority claim.

## Theorem

Let $`M`$ have rank $`n`$, and let $`B_1,\ldots,B_n`$ be bases (with occurrences distinguished between rows). Suppose there is a reference basis $`B`$ for which
```math
\sum_{i=1}^n |B_i\setminus B|\le n.
```
Then the row occurrences can be partitioned into $`n`$ transversal bases. This is a total distance bound: no restriction is imposed on individual row distances, the field, or representability.

## Exchanging the reference labels and assigning Latin columns

In row $`i`$, label every element in $`B_i\cap B`$ by itself. Match the remaining elements $`r\in B_i\setminus B`$ bijectively to labels $`y\in B\setminus B_i`$ such that $`B-y+r`$ is a basis; call these special row entries. Such a matching follows by Hall's theorem on the fundamental circuits. If $`X\subseteq B_i\setminus B`$ has neighbor set $`Y\subseteq B\setminus B_i`$, each element in $`X`$ belongs to the span of $`Y\cup (B_i\cap B)`$, since all other members of its fundamental circuit belong to the common elements. Independence of $`X\cup(B_i\cap B)`$ gives $`|X|\le |Y|`$. Thus every row has each reference label exactly once.

A Latin square of order $`n`$ prescribes one placement of the label set into the $`n`$ output columns in each row. Consequently a column with zero special entries is $`B`$, and one with one special entry is one of the audited single exchanges. To use this, preassign every special entry to a distinct output column and put its label in that cell of the partial Latin square. Row labels are distinct, and every prescribed column has one entry. When the total number of specials is at most $`n-1`$, Evans's completion theorem gives the required Latin square.

At exactly $`n`$, use the classification of partial Latin squares with $`n`$ entries by Andersen and Hilton. In its one-prescription-per-column case, the only noncompletable pattern (up to permuting rows, columns and symbols) has the following incidence form: there is a row $`i_0`$ with special-label set $`Y`$, and a label $`x\notin Y`$; all other special cells carry label $`x`$, in distinct rows other than $`i_0`$. Both sets of cells are nonempty. This follows from the three types in Figure 6 of the [published survey proof](https://ajc.maths.uq.edu.au/pdf/49/ajc_v49_p127.pdf), p. 137: Type 2 is exactly the row block plus repeated-symbol diagonal; in Types 1 and 3, the column block must have one entry, and in the transposes the same conclusion follows by interchanging the two block sizes. When Type 1 has one cell in its column block, the repeated-symbol block in the incidence description consists of just the lone off-row cell. One can equivalently check the figure by noting that a block of length greater than one in any prescribed column is inadmissible here.

If the pattern is not exceptional, complete and finish as before. For the exceptional pattern, write $`k=n-|Y|`$ for the number of rows with the single special label $`x`$; the remaining rows have no specials. Select one of these $`k`$ rows and let $`r`$ be its $`x`$-replacement. Pick a label $`y\in Y`$, and let $`s`$ be its replacement in row $`i_0`$. Use any Latin square whose row $`i_0`$ is the identity (columns named by their labels in that row). Permute all other rows of that square so that their $`x`$-cells for the $`k`$ deficient rows lie in exactly
```math
\bigl(B\setminus(Y\cup\{x\})\bigr)\cup\{y\},
```
with the selected row placed at column $`y`$. There are $`k-1`$ columns from the first set and one from the second; every column other than $`x`$ is available for the $`x`$-cell of precisely one row, so these row moves exist. Now the only double-special column is $`y`$; column $`x`$ has no specials. All other columns are bases by single exchange.

Contract $`S=B\setminus\{x,y\}`$ to get rank two. We know $`y,r`$ and $`x,s`$ are independent pairs, and $`x,y`$ is a basis. If $`r,s`$ are independent, column $`y`$ is already a basis. Otherwise $`r,s`$ are nonloops in the same parallel class of this rank-two contraction. Thus $`x,r`$ and $`y,s`$ are both independent. Swap the actual entries $`x,s`$ in row $`i_0`$ between columns $`x,y`$, without moving anything else. Column $`y`$ becomes $`S+r+x`$, while column $`x`$ becomes $`S+y+s`$. Both are bases and every row still makes one contribution to each output column. This resolves the exceptional Latin-square case and proves the theorem. Rank one is immediate separately.

## Sources and limitations

- [Sauermann, Rota's basis conjecture holds for random bases of vector spaces](https://www.sciencedirect.com/science/article/abs/pii/S0195669823001543), states the exact conjecture and distinguishes vector and matroid versions. [Montgomery and Sauermann](https://arxiv.org/abs/2508.05601) give asymptotically tight packing and covering relaxations.
- [Ercan, dimension/characteristic](https://arxiv.org/abs/2612.11136) $`p`$ and [linear saturation and balanced multiplicities](https://arxiv.org/abs/2612.11180) are recent distinct results. [Rota's basis conjecture for random trees, 8 December 2026](https://arxiv.org/abs/2612.13854) is probabilistic and is not used here.
- [Andersen and Hilton's classification as stated in Bobga, Goldwasser, Hilton and Johnson, p. 137](https://ajc.maths.uq.edu.au/pdf/49/ajc_v49_p127.pdf) and [Chang on complete diagonals](https://doi.org/10.4153/CMB-1979-062-3) supply the Latin completion context. The mathematical step here is using completion for arbitrary matroid exchanges and treating the only $`n`$-entry obstruction by rank-two contraction and a two-column swap.
- Searches for bases close by one exchange, total exchange distance to a common reference basis, and the Evans/Andersen–Hilton connection did not identify an earlier matching theorem in the checked sources. This is a bounded search, not a priority guarantee.
