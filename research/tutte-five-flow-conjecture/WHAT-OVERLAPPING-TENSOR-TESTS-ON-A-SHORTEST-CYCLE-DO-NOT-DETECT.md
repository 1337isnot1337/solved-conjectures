# What overlapping tensor tests on a shortest cycle do not detect

The number of successful reconnections at a claw can be large even if the original pairing fails. Closing the surrounding cycle a few vertices at a time does not by itself resolve the distinction. For every prescribed window length, there is a single nonnegative integral boundary weight for a rim such that **every window sees an actual sum of forest tensors and the whole rim has no allowed flow**. The boundary weight itself violates a two-port identity for graphic exteriors. Hence the example separates information available from overlapping closures from information available before the closures. [Single-claw identities](SIMULTANEOUS-CLAW-RECONNECTIONS-OF-OPTIMAL-FIVE-FLOWS.md).

## The windows

Work over the field of five elements. Take a cycle on $`g`$ vertices $`v_i`$. At each $`v_i`$ attach a fringe vertex $`a_i`$ by a spoke. The other two incidences at $`a_i`$ are labelled outer ports. Orient the rim consistently. Write $`z_i`$ for the current after $`v_i`$, and put $`s_i=z_{i-1}-z_i`$ on its spoke. The two outer currents at $`a_i`$ sum to $`s_i`$.

Fix $`L\ge3`$ and $`g\ge20(L+1)`$. For a cyclic interval $`I`$ of $`k\le L`$ consecutive positions, let $`T_I`$ be the induced tree on its rim and fringe vertices. Its boundary comprises two rim edges and $`2k`$ outer ports. A nonzero word on this boundary has at most one conserving extension on the tree. It has one extension if and only if the signed boundary sum is zero, allowing internal currents to vanish. Denote this conservation indicator by $`S_I`$ and the indicator of an everywhere nonzero extension by $`P_I`$.

There exists one integer weight $`W\ge0`$ on complete outer words, invariant under rim rotations, reflections and nonzero scalar multiplication, with the following properties.

* Closing the complete rim against $`W`$ gives zero. Every rim edge and every spoke has positive count as the unique zero.
* Closing everything outside $`T_I`$ against $`W`$, with all exterior currents required nonzero, gives exactly $`C9^{-k}(S_I-P_I)`$ on the remaining nonzero ports. The same positive constant $`C`$ works on every window.
* The difference $`S_I-P_I`$ is a sum of actual forest flow tensors with nonnegative coefficients. Specifically, delete a nonempty subset of internal edges of $`T_I`$ and sum over all such subsets. A boundary word has a flow on the resulting forest precisely when its unique conserving row on the tree has exactly those deleted edges zero. The supports are disjoint.

## One distribution for all overlapping windows

Take every nonempty set $`D`$ of prospective holes contained among the internal edges of at least one window. There is a unique shortest interval $`J`$ containing the positions of all its spokes and both end positions of all its rim edges. Indeed these positions lie in an arc of length at most $`L<g/2`$. Let $`j=|J|`$. Count the $`n_J(D)`$ conserving rows on $`T_J`$ with every boundary current nonzero and exactly $`D`$ zero. Give this choice of $`D`$ total weight $`n_J(D)/9^j`$ and divide it equally among those rows. Choices of zero weight can be omitted.

Extend each such row by $`L`$ further good positions at either end. At a new position the previously exposed rim edge is nonzero. There are three choices of the next nonzero rim current distinct from it and three ordered nonzero splits of the resulting nonzero spoke current. Make these nine choices uniformly and independently at each extension step in either direction. Every longer window $`I\supseteq J`$ with $`|I|\le L`$ lies inside this extension.

Complete the remaining gap without adding a zero. Between the two fixed nonzero end values insert a string of nonzero rim currents with consecutive values distinct. Use up to three initial padding values to make the remaining number a multiple of four, then repeat one permutation of the four nonzero values. The first and last of the permutation can be chosen different from the adjacent fixed values. There are at least $`g-3L-4`$ entries in the periodic stretch. Each nonzero rim value occurs there more than $`L`$ times. Split each remaining nonzero spoke into two nonzero outer currents. All choices can be made with rational weights.

Push forward to the outer words, adding weights if necessary. For fixed outer word, any conserving extension has rim currents $`z_i+t`$ with a single $`t`$, since all spoke sums are fixed. If $`t\ne0`$, more than $`L`$ rim edges become zero. Such an extension cannot contribute even if all internal edges of a single window are allowed zero. For $`t=0`$ the zero set is exactly $`D`$. Thus no full rim flow survives. Each singleton spoke set has a row, by taking equal nonzero rim values and opposite outer currents. Each singleton rim set has a row, by taking zero between two nonzero rim values and splitting both adjacent nonzero spoke sums.

To compute the exterior response on a window, fix a balanced word at its boundary and let $`D`$ be the zero set of its unique row. Only the baseline choice with this $`D`$ can enter. Conversely the probability weight on its specified local realization, if $`D\ne\varnothing`$, is
```math
 \frac{n_J(D)}{9^j}\frac{1}{n_J(D)}9^{-(k-j)}=9^{-k}.
```
Every installed outer word sums to zero. An exterior completion therefore requires the boundary word to balance, so all other words have response zero. Averaging the weights over the stated symmetries preserves all window formulas, and clearing denominators gives $`C`$. [Exact checks of the extension counts](verify_cycle_window_obstruction.py).

For a three-position window, put back the fringe vertex at each end. The six-port remainder is the cubic claw on the middle vertex. Every balanced six-port word with nonzero entries extends uniquely through that claw allowing zeros. Each of the two restored outer fringes splits its nonzero connecting current in three ways. Their nine choices give the same positive weight on every word failing this claw and zero on every passing word. Thus the original pairing is the only failed pairing at each center. For an alternative sharing an original pair this follows by the private-spoke count identity. For a disjoint alternative the union of the two matchings is a six-cycle. Give one original pair values $`(1,1)`$, the next $`(1,2)`$ and the last $`(t,-t)`$. The link of the alternative between the first two pairs is nonzero for either endpoint choice. The other two links exclude at most two of the four possible nonzero $`t`$. This yields a word failing the original and passing the alternative.

## An actual exterior forbids this global law

In any graphic flow count, leave two outward port currents $`x,y\ne0`$ and sum over all the other nonzero port currents. The resulting function has the form
```math
 c+d\,\mathbf{1}_{x+y=0}.
```
Indeed, inclusion-exclusion on the internal edge constraints gives a linear combination of partition tensors, with one zero-sum equation per block of ports. If the two ports lie in different blocks, each completion count is independent of its specified nonzero value by scalar symmetry. In a common block the completion count depends only on whether $`x+y`$ is zero, again by scaling. Sums of graphic weights obey the same identity. For any positive such ensemble the three events $`y=x,\,y=2x,\,y=3x`$ have equal probability, so the probability of equality is at most $`1/3`$.

Put back all fringe vertices with their spokes exposed and discard words having any zero spoke. The resulting mass is positive because the single rim-edge choices survive. Every retained assignment has $`s_i=s_{i+4}`$ at at least $`g-3L-9>g/3`$ positions by the periodic stretch. The expected number of these equalities would be at most $`g/3`$ for a genuine graphic exterior, by applying the two-port identity at each position. This proves that the constructed boundary weight cannot be supplied by a graph or a positive sum of graphic exteriors. Local closure tests of any fixed length miss this particular inconsistency. A genuine minimum counterexample would have to satisfy these global marginal constraints as well as its local tests.
