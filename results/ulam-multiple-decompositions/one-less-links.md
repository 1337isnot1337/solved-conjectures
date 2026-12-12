# A single exceptional pair profile

We finish the [critical estimate for q inputs](one-less.md) in the exceptional case of the [row choices](one-less-rows.md). Here $`u=C`$ and a system B has weight q on every pair. Its weight on any nonempty j-set is $`(j-1)q`$ by successive extension and the total F. We have $`v+X\ge C+q>C+e`$ since $`e\le1`$. Hence (4) of the profile estimates implies $`v=C`$ and every R other than B has pair weights zero. We call those other systems the remaining systems.

## Choosing the positions in links

Take as centres the heavy position in A and any one fixed position in every other input. Links have q positions. Write P for the A link and Q for the B link. Write i for an input or link index. For b positions in a link use weights
```math
 f_i(S)=w_i(S+\text{centre})-w_i(\text{centre}),
 \qquad N_i(b)=\max_{|S|=b} f_i(S),\qquad
 E_b=bC-\sum_i N_i(b).
```
The functions are supermodular. In Q one has $`f_Q(S)=bq`$. In P the total is one. In P and all the remaining links the singleton weights vanish. We have
```math
 E_1=C-q,\qquad E_b\ge D_{b+1}\ge F/2-1 \quad(2\le b\le q-1).
```
Indeed the centre weights sum to C, so the first comparison uses only the maxima on sets including them.

Choose a row in each link other than Q so that for all sets S of b columns with $`1\le b\le q-1`$,
```math
 f_i(S+\text{row})-N_i(b)\lt q+E_b .
 \tag{1}
```
This holds automatically in P. For a remaining link mark a set T of size $`b+1`$ if $`f_i(T)-N_i(b)\ge q+E_b`$. The difference would exceed $`F/2`$, so two distinct marks are impossible by the same supermodularity argument as in the row choices. The full set cannot be marked. Indeed for $`b=q-1`$, the left side of the equivalent bound
```math
 f_i(T)+\sum_{\ell\ne i}N_\ell(q-1)\lt(q-1)C+q
```
is at most $`(q-2)F+(q-1)q+1=q^3-q^2-q+1`$ and the right side is $`q^3-q^2+1`$. Take a row outside the possible mark. In Q every row satisfies (1) since each difference is q. Any column orders work.

## Extracting a succession of links

Choose a small fixed $`\xi>0`$ with $`100qC\xi`$ smaller than one and all strict margins in (1). Take the tolerance in (1) of the [profile estimates](one-less.md) at most $`\xi`$. There are $`O(n^\xi)`$ A centres on selected tuples. Some number $`1\le J\le n^{2\xi}`$ of its highest selected-degree centres each carry $`\gg m/J^2`$ selected tuples, by summing the convergent series of inverse squares.

Process these J centres in order, stopping at h hits. Exclude all $`O(h)`$ previously used vertices in each input. In A this costs at each centre at most $`O(h m n^{-1+\xi})=o(m/J^2)`$ by the pair weight C there. Other centres are in a separate class from the link positions. In every other input it costs $`o(m)`$ selected tuples in total by the singleton bounds. Thus choose a fresh centre in each of these inputs with $`\gg m/n`$ remaining selected tuples.

At each step retain link sizes $`m_i\asymp m/n=t^q`$ in Q and the remaining systems and $`m_P\asymp m/J^2`$. From the original degree bounds, the maximum degree in link i on prescribed positions S, divided by $`m_i`$, is at most
```math
 n^{-|S|+f_i(S)/C+6\xi}
 \tag{2}
```
for large n. This includes the loss from $`J^2`$. Set $`W_J=W+2\log J`$. It suffices to obtain $`\gg h/W_J`$ common link edges at each step. Restoring the centres and using disjoint vertices between steps gives a single common piece. Either we reach h or we get $`\gg Jh/W_J\gg h/W`$ edges. We may trim any step at $`\lceil h\rceil`$ hits.

## Matching or switching

If at least half of Q has an endpoint of degree at most $`m_Q/h`$, choose a position where this occurs on a constant fraction of the tuples, and retain that fraction, using the position as row. Apply [the matching count](matching.md). Row agreement alone costs $`O(1/h)`$ by the choice and the other singleton bounds. For b positive, agreement also in a column set S saves at least
```math
 \left((b+1)C-f_i(S+\text{row})-\sum_{\ell\ne i} N_\ell(b)\right)/C-6q\xi
```
in the exponent of the normalized pair count, up to constants. By (1) this exceeds $`1-q/C`$. Hence the resulting common size is $`\gg h`$.

Otherwise a positive proportion of Q lies on $`O(h)`$ vertices. We specify the changes to [the simultaneous switching argument](switches.md). Put $`d=q-1`$. Choose a row in Q such that a positive proportion of its edges on this support have row degrees u between $`c t^d/L`$ and $`C' t^d`$. As there, one can discard the edges entirely on the vertices of degree above $`C't^d`$, take one row position occurring often among the other endpoints, and discard low degrees. In each target link discard rows of degree below $`c' m_i/n`$ for a sufficiently small constant $`c'`$.

Independently sample column images in each target. For a fixed Q row and fixed tuple of target rows the hit mean satisfies
```math
 \mu\gg u\prod_{i\ne Q}(m_i/n^q)
 \gg u\,n p^{q-1}/J^2.
```
Use $`s=\lceil\eta u L/(t^d W_J)\rceil`$. Since $`t^q=m/n`$, for $`s\ge2`$ we obtain
```math
 s/\mu\ll J^2 L/(t^d n p^{q-1})=\exp(W_J-1).
```
The switch count excludes $`O(sh^{d-1})=o(u)`$ source edges and therefore gives $`\mathbb E(H-s+1)_+\ge \mu n^{-\xi}`$ for the hit count H, taking $`\eta>0`$ sufficiently small. The estimate is uniform in J since $`s-1\le\eta C' L/W_J`$.

Let M be the sum of the means over target row tuples. For two hits sharing b positive columns, the source ratio is $`O(h^{d-b}/u)=n^{-b+bq/C+o(1)}`$. Using (2) in the targets, the variance of the sum of positive parts divided by $`M^2`$ is thus bounded by
```math
 \sum_{b=1}^d O\left(n^{-E_b/C+6q\xi+o(1)}\right)=o(n^{-2\xi}).
```
If a target row must also agree, (1) gives savings strictly above $`1-q/C+8\xi`$ as in the matching case, also at zero columns by the singleton bounds. This bounds the expected sum of squared target row counts by $`M^2 n^{-1+q/C-8\xi}`$ for large n.

The final selection in the switching argument now applies. Repeated images in the columns cost $`O(Mh/n)`$ hits in expectation. For a fixed source row with probability tending to one the surviving sum of positive parts exceeds $`M n^{-\xi}/2`$, while the sum of squared target row counts is at most $`M^2 n^{-1+q/C-6\xi}`$. Keep good source rows of total degree $`\gg t^q`$ by averaging. Until h hits have been reached the contribution of used target rows is $`o(M n^{-\xi})`$ by Cauchy–Schwarz. Taking s hits with fresh target rows per good source row yields $`\gg h/W_J`$ hits unless we reach h earlier, as required. This proves the critical estimate.
