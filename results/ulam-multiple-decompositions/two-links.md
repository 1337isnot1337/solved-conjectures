# Equality in the first column with two fewer inputs

This settles the remaining case in [the critical estimate](two.md). Here $`u=C`$ and one R, called B, has weight q on every pair. Consequently every nonempty j-set in B has weight $`(j-1)q`$ by successive extension and the total F. Since $`v\ge C+e`$, case (1) there is impossible. Hence $`v=C`$ and every R other than B has pair weights zero.

## The link bounds

Take as centre positions the heaviest position in A and one arbitrary position of each other input. Call the respective links in A and B the P and Q links, and call the others remaining links. Use the notation of [the link proof with one fewer input than positions](one-less-links.md),
```math
 f_i(S)=w_i(S+\text{centre})-w_i(\text{centre}),\quad
 N_i(b)=\max_{|S|=b}f_i(S),\quad
 E_b=bC-\sum_i N_i(b).
```
Here each link has q positions. The P link has total $`q+1`$, the Q link has weight $`bq`$ on b positions, and every remaining link has total F. All singleton weights vanish except in Q. Thus
```math
 E_1=C-q,\qquad E_b\ge D_{b+1}\quad(2\le b\le q-1),
```
since the centre weights sum to C.

Choose a row in each link and align the columns so that for every set S of b columns
```math
 f_i(S+\text{row})+\sum_{\ell\ne i} f_\ell(S)\lt q+bC\qquad(1\le b\le q-1).
 \tag{1}
```
This holds for every row in P and Q by the bounds in (3) of the critical estimate. For any remaining link mark a set T of size $`b+1`$ if $`f_i(T)-N_i(b)\ge q+E_b`$. The full set cannot be marked since
```math
 f_i(T)+\sum_{\ell\ne i}N_\ell(q-1)
 \le (q-3)F+(q+1)+(q-1)q
 =(q-2)F+1\lt(q-1)C+q .
```
A pair mark costs at least C, a triple mark at least $`F/2-1`$, and larger marks cost strictly above $`F/2+1`$. Adjoining a mark to a set missing any of its positions gains at least its cost by supermodularity. Thus two marks can occur only for triples. The union of two distinct marked triples contains all others, since three gains of $`F/2-1`$ exceed F. This union has at most six positions. Whenever possible choose the row outside all marks, allowing arbitrary column order.

The sole remaining possibility is that q is six and two marked triples cover all the positions. There are then only two such triples, and they are disjoint. This can occur in at most one remaining link. Indeed, if two links had triple marks then
```math
 \sum_i N_i(3)\ge 2C+E_2+2q>3C-E_3,
```
using $`E_2\ge D_3`$ and $`E_3\ge D_4`$, as in the [row argument](two-rows.md). Take any row, and in this link put the two nonrow positions of the triple through it on a pair of columns minimizing the sum in the other links. With m the weight of the triple, the total is at most
```math
 m+\tfrac23(3C-E_3-m)\lt2C+q
```
by nondecreasing mean increments in a random column order and $`2E_3+3q>F`$. This proves (1). The Q link has uniform weights by size, so its row and column choices may still be made freely.

## Extracting link edges

Apply the [linked proof](one-less-links.md) from the extraction of a succession of links onwards with $`k=q-1`$ inputs, $`C=q^2-q-1`$, and q positions in the links. We detail the estimates that depend on these parameters.

Take $`\xi>0`$ sufficiently small relative to the strict margins in (1) and the positive $`E_b`$, and choose the profile tolerance at most $`\xi`$. As there, $`1\le J\le n^{2\xi}`$ centres in A each give $`\gg m/J^2`$ selected tuples. Excluding $`O(h)`$ previously used vertices in the link classes at one such centre costs $`O(h m n^{-1+\xi})=o(m/J^2)`$ in A, since $`v=C`$. In the other inputs it costs $`o(m)`$ in total, leaving a fresh centre with $`\gg m/n=t^q`$ tuples in each. The relative maximum degrees in the links on prescribed coordinates S are at most
```math
 n^{-|S|+f_i(S)/C+6\xi}.
```
If Q has a low endpoint on at least half the tuples as in the linked proof, the matching count works. At zero columns its chosen row has relative degree at most $`1/h`$ and all other rows have a fixed power saving over this. At positive b the normalized pair counts with an agreeing row save strictly more than $`1-q/C`$ in the exponent by (1).

Otherwise use the small support in Q and switch, with $`d=q-1`$ columns, $`W_J=W+2\log J`$ and row degree a between constant multiples of $`t^d/L`$ and $`t^d`$ as there. Take a sufficiently small constant $`\rho>0`$. The switch parameters satisfy
```math
 s=\lceil\rho a L/(t^d W_J)\rceil,\qquad
 \mu\gg a n p^{k-1}/J^2,\qquad
 s/\mu\ll J^2 L/(t^d n p^{k-1})=\exp(W_J-1)\quad(s\ge2).
```
Indeed the P link contributes $`\gg n p/J^2`$ to the density product and the $`k-2`$ other targets each contribute $`\gg p`$. Since $`s-1=O(\rho L/W_J)`$, the switch bound again gives expected positive part at least $`\mu n^{-\xi}`$. For b shared columns the source ratio is at most $`n^{-b+bq/C+o(1)}`$, using the Q support of order at most h. The normalized variance savings before tolerance errors are therefore $`E_b/C`$. With target row agreement the savings are strictly above $`1-q/C`$ by (1), including zero columns by the target singleton bounds. These fixed margins absorb all tolerance errors by our choice of $`\xi`$, and repeated images cost a fraction $`O(h/n)`$.

The same second moment and selection argument thus gives $`\gg h/W_J`$ edges per step until reaching h hits. Together the fresh centres give $`\gg Jh/W_J\gg h/W`$ edges if h has not already been reached. Restoring the centres proves the required estimate.
