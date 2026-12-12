# Equality in the growing-gap estimate

The remaining case of [the window estimate](band.md) has $`u=C`$ and an R system with every pair of weight q. In that system every nonempty j-set weighs $`(j-1)q`$ by extending one position successively and using the total F. Since $`v\ge u+e`$ the pair alternative (3) in the window estimate is impossible. Thus $`v=C`$ and all other R systems have pair weights zero.

Take centres at the heaviest singleton in A and at any one fixed position in each R system. Call the A link P and the link of the exceptional R system Q. With q positions in each link put
```math
 f_i(S)=w_i(S+\text{centre})-w_i(\text{centre}),\quad
 N_i(b)=\max_{|S|=b}f_i(S),\quad E_b=bC-\sum_i N_i(b).
```
In P the total is $`F-C=aq+1`$. In Q the weight on b positions is $`bq`$. Every remaining link has total F. All singletons outside Q have weight zero. Consequently
```math
 E_1=C-q,\qquad E_b\ge D_{b+1}\quad(2\le b\le q-1),
```
since the weights of the centres sum to C.

We choose a row in each link so that for each set S of b columns
```math
 f_i(S+\text{row})-N_i(b)\lt q+E_b\qquad(1\le b\le q-1).
 \tag{1}
```
In P and Q this holds for every row by (4) in the window estimate and $`aq+1=q+\Delta\lt F/2-\Delta`$. In each other link mark a set T of size $`b+1`$ if $`f_i(T)-N_i(b)\ge q+E_b`$. The full set cannot be marked since
```math
 f_i(T)+\sum_{\ell\ne i}N_\ell(q-1)
 \le(k-2)F+aq+1+(q-1)q=(k-1)F+\Delta\lt(q-1)C+q.
```
Pair marks cost at least C, triple marks at least $`B=F/2-\Delta`$, and larger marks strictly more than $`F/2+\Delta`$. As in [the row proof](band-rows.md), adjoining a mark to a set missing any of its positions gains at least the cost by supermodularity. Thus two marks can coexist only for triples. Then any two distinct marked triples cover all marks since $`3B>F`$. Their union has size at most six, less than q. Choose a row outside all marks, giving (1) in every column order.

## Matching and switching in the links

The [link proof with one fewer input](one-less-links.md) now applies from the extraction of a succession of links onwards, with k inputs, the present C and q positions in each link. Here are the parameter checks.

Choose a positive tolerance $`\xi`$ sufficiently small in terms of q, C and the strict margins in (1) and $`E_b>0`$. As there, some $`1\le J\le n^{2\xi}`$ centres in A each carry $`\gg m/J^2`$ selected tuples. Excluding $`O(h)`$ used vertices costs $`O(hm n^{-1+\xi})=o(m/J^2)`$ at a fresh such centre by $`v=C`$. In each other input it costs $`o(m)`$ in total, leaving a fresh centre carrying $`\gg m/n=t^q`$ tuples. The link degrees on S relative to the retained size are at most $`n^{-|S|+f_i(S)/C+6\xi}`$.

If at least half the Q tuples have a low endpoint as there, a constant fraction have one in the same row position, which is still free. In the matching count the relative row degree there is at most $`1/h`$ up to constants. All other rows have a fixed power saving over this. The normalized agreement counts with positive b save strictly more than $`1-q/C`$ in the exponent by (1). This gives $`\gg h`$ common edges.

Otherwise use the small support of Q to switch with $`d=q-1`$ columns, $`W_J=W+2\log J`$ and source row degree z between constant multiples of $`t^d/L`$ and $`t^d`$ as there. For sufficiently small fixed $`\rho>0`$ we have
```math
 s=\lceil\rho zL/(t^d W_J)\rceil,\qquad
 \mu\gg z n p^{k-1}/J^2,\qquad
 s/\mu\ll J^2 L/(t^d n p^{k-1})=\exp(W_J-1)\quad(s\ge2).
```
Indeed P contributes $`\gg np/J^2`$ to the density product and each of the $`k-2`$ remaining targets contributes $`\gg p`$. Since $`s-1=O(\rho L/W_J)`$, the same switch count gives expected positive part at least $`\mu n^{-\xi}`$. With b shared columns the source ratio is at most $`n^{-b+bq/C+o(1)}`$ by the Q support of order at most h. Thus the normalized variance savings before tolerance errors are $`E_b/C`$. With target row agreement the savings exceed $`1-q/C`$ strictly by (1), also at zero columns by the singleton bounds. Our choice of $`\xi`$ absorbs the tolerance losses. Repeated images cost a fraction $`O(h/n)`$.

The same second moment and selection argument gives $`\gg h/W_J`$ common link edges at each step until reaching h hits. Restoring the centres gives one common piece, of size $`\gg Jh/W_J\gg h/W`$ if h has not already been reached. This proves the remaining estimate.
