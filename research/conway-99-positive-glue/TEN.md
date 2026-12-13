# Weight ten in the two binary codes of a Conway graph

[Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Notation and weight eight](BINARY.md) · [Integer checks](ten_check.py) · [Sources](SOURCES.md)

Assume a strongly regular graph of parameters $`(99,14,1,2)`$ with adjacency matrix $A$. The image and kernel in this note are over the binary field. Write $`A_w`$ for the number of image words of weight $w$. Let $`U=3I-A+J/9`$, and let $`y_3`$ be the number of vectors of squared norm six in the original lattice

```math
M=\{Uz/\sqrt7:z\in\mathbb Z^{99},\ 3\mid\textstyle\sum z_i\}.
```

Let $F$ count the distinct norm-six vectors from nonedge differences, signed three-site paths, signed six-sets with eight induced edges, and differences of disjoint anticomplete triangles, as in the [previous bound](BINARY.md#squared-norm-six). The bound applies at every remaining rank and for either translated minimum. It assumes no automorphism.

**Claim.** There are at most four possible induced graphs of image words of weight ten, and at most eight for kernel words. Moreover

```math
y_3\ge F+64A_8+25A_{10}.
```

In the prism-free case one can use $`F=73920`$. The bound does not force a word of weight ten, or settle existence.

## The support list

Let $S$ have size ten, and put $`d_i=|N(i)\cap S|`$ on all vertices. Inside the degrees are odd for the image and even for the kernel. Outside they are even in either case. Write $e$ for the number of edges in $S$. The congruence in the [integral split calculation](BINARY.md#integral-split-counts) gives $`e\equiv1\bmod4`$ in the image and $`e\equiv0\bmod4`$ in the kernel. Two useful equations are

```math
\begin{aligned}
\sum_{i\in S}\binom{d_i}2+\sum_{i\notin S}\frac{d_i(d_i-2)}2&=20,
\\ \sum_{j\in S\cap N(i)}d_j+\sum_{j\in N(i)\setminus S}(d_j-2)&=4+d_i\qquad (i\in S).
\end{aligned}
```

The first follows from the common-neighbor count after subtracting half the boundary size. The second uses $`Ad=12\mathbf1_S+20\mathbf1-d`$ at $i$. Call an outside vertex of degree four into $S$ a block and identify it with its four contacts when discussing incidence.

### Image

If $`d_i=1+2h_i`$ inside, then $`e=5+\sum h_i`$ and the inside cost in the first equation is at least $`3\sum h_i`$. Thus $`e=5,9`$.

* At five edges $S$ is a matching. Each site needs exterior excess two by the second equation, so there are five blocks and all sites lie in two of them. All other exterior degrees are zero or two.
* At nine edges there are $j$ vertices of degree five, $`4-2j`$ of degree three, and the rest are leaves, for $`j=0,1,2`$. Indeed a degree seven alone exceeds the budget. There are $`2-j`$ blocks, and all other outside degrees are zero or two. No two leaves can be adjacent, since they would both need two blocks, violating the single common neighbor on an edge.

The nonleaves therefore span one fewer edge than their number. For two or three nonleaves this gives an edge or a path. In the three-vertex path the degree-five vertex must be central. Otherwise the middle vertex of degree three sees degrees five, three and one, exceeding seven. With four nonleaves all of degree three, a nonleaf with $h$ neighbors among them lies in $`2-h`$ blocks. So they induce a path or a triangle and an isolated vertex. In the latter case the isolated vertex is in both blocks, and its three leaves each need one. Some block would have two common neighbors with its adjacent center. This leaves just the four shapes below. Attach leaves to the displayed core to obtain the displayed full degrees.

| Core | Full degrees along core | Leaves | Blocks |
| --- | --- | ---: | ---: |
| Five disjoint edges, no nonleaves | | 10 | 5 |
| Edge | 5, 5 | 8 | 0 |
| Three-vertex path | 3, 5, 3 | 7 | 1 |
| Four-vertex path | 3, 3, 3, 3 | 6 | 2 |

### Kernel

The first equation gives $`2e\le 10+20`$ by $`d\le1+\binom d2`$ for integral degrees, so $`e=0,4,8,12`$.

* At zero or four edges we get ten isolated vertices or a square and six isolated vertices. A degree four would already require degree sum at least twelve.
* At eight edges a degree six is impossible by the budget and its six positive-degree neighbors. If there are $j$ sites of degree four, there are $`8-2j`$ of degree two and $`2+j`$ isolated. The exterior budget is $`12-4j`$. For $`j\ge1`$ there are $`3-j`$ blocks. Each isolated site must lie in two blocks. This is impossible, since even when $`j=1`$ the two blocks would have three common neighbors. Thus there are two isolates, with the remaining eight sites forming an eight-cycle, a five-cycle and a triangle, or two squares.
* At twelve edges the unique even degree list within budget has two fours and eight twos. For example $`\binom{d}2\ge 1+5(d-2)/2`$ for even nonnegative $d$, with equality only at two and four. This lower bound sums to twenty. Every degree-four site therefore sees only degree-two sites by the second equation. Every degree-two site sees one of each. The two centers have disjoint sets of four neighbors, with a matching on these eight vertices. It has zero, two or four crossing edges, determining the shape up to relabeling.

## Sign the trees

For an image support sign its indicator by $`n_i=\pm1`$ on the support. Use $`p=Un/2`$. If the sum is zero or six then $`p/\sqrt7\in M`$ by the [same integral shift as for octads](BINARY.md#from-a-matching-octad-to-the-projection-shells). In fact $`4n-Un/2`$ has integral coordinate differences, constant fractional part a multiple of one third, and sum divisible by three. Subtract its constant fractional part and apply $U$. The result is $p$.

First take one of the three trees. Sign exactly two leaves negative. The two cut edges give $`n^tAn=10`$, so $`(p,p)=7(30-10+4)/4=42`$. Put $`q=p-\mathbf1/3=(3I-A)n/2`$. The following observations concern $q$.

* Both negative leaves have value $`-2`$, all other leaves have value one. A center of degree three or five has value $`(3-d_i)/2`$ plus the number of negative leaves it sees.
* The outside values are between $`-2`$ and one. The only outside positive entries are sites with precisely the two negative leaves as contacts. An outside $`-2`$ is precisely a block missing both negative leaves.
* Let $H$ count the entries $`-2`$, $V$ those equal to two and $T$ all positive entries. Then $`2\le H\le3`$ and $`V\le1`$. Indeed, in the four-center tree each leaf meets a block, so at most one block misses both negatives. Further $`T+2V+H=10`$, by $`\sum q_i(q_i+1)=20`$ from $`\sum q_i=-33`$ and $`q^2=53`$.

At most $`4-H-V`$ positive sites are outside the support. The two negative leaves have two common neighbors. If $`V=1`$ one is a center. If $`H=3`$, a further common neighbor is a block or a degree-five center. Indeed in the four-center tree both leaves must hit the one block not missed. In the three-center tree both must miss its unique block, so both attach to the degree-five center by the second equation. These witnesses do not count as outside positive sites.

This recovers the representation uniquely among all these tree signings. Two signings giving the same $q$ agree on at least $`4-H`$ negative leaves and at least $`T-2(4-H-V)`$ positive sites, six agreements in total. They never have opposite signs on a common site. Thus their difference has squared norm at most eight. It has zero sum and is killed by $U$, so it must vanish by the [minimum twelve in the positive eigenspace](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md).

To check disjointness, the fractional part leaves only three earlier families to consider. The path marks have two entries equal to two after removing the fraction. The octad marks have just one $`-2`$. Finally, for $`p=-U\mathbf1_B`$ on a six-set $B$ of eight edges, $q$ equals the degree into $B$ minus four on $B$ and the degree into $B$ minus one outside. Hence $B$ contains all $H$ sites with value $`-2`$. The sum of $q$ on $B$ must be $`-8`$. At $`H=2`$ the four remaining sites all have value $`-1`$. At $`H=3`$ they have values $`-1,-1,0`$. But each negative leaf would need two neighbors on $B$. Its inside neighbor has nonnegative value. Among outside sites, neighbors of negative value can only be blocks seeing this negative leaf and three positives. There is at most one such block, and none at $`H=3`$ by the preceding description. No such $B$ exists.

Negating gives new marks with the opposite fractional part. Each tree therefore contributes at least $`2\binom62=30`$ distinct vectors, more for trees with more leaves.

## Sign the matchings

On a matching of five edges use a balanced signing $n$ which splits exactly one edge. There are $`5\cdot2\cdot6=60`$ choices. Here $p$ is integral, with $`p^2=42`$ since $`n^tAn=6`$. On the split edge $`h_+h_-`$ the values of $p$ are $`2,-2`$ respectively. The unsplit edges have values $`1,1`$ or $`-1,-1`$. A site outside with magnitude two must be a monochromatic block, with the opposite sign to its four contacts.

### Multiplicity with the split edge specified

Fix $p$ and $`h_+h_-`$. We prove that there are **at most two representations**. Write $X,Y$ for the four remaining positive and four remaining negative sites of a representation. Write $r,s$ for the numbers of entries of $p$ equal to $`2,-2`$ respectively. Let $`P_0,N_0`$ be the sites of value $`1,-1`$ respectively adjacent to neither endpoint of the split edge. They contain $X,Y$ respectively.

The total negative mass of $p$ is $`21-r-s`$ by $`\sum p_i=0`$, $`p^2=42`$. At least eight of this mass neighbors $`h_+`$ by $`Ap=-4p`$. Thus

```math
|N_0|,\ |P_0|\le 13-r-s\le11.
```

The positive bound follows by sign reversal. Compare two distinct representations. They have at most two common sites besides the split edge, since again their difference is a nonzero integral positive eigenvector of squared norm at least twelve.

If two positive sites coincide, there is no shared negative site and both remaining positives of the first representation must see all four negatives of the second. Indeed those six sites are the positive support of the difference. Each needs at least three neighbors in it, and the four form a matching, so each of the four sees both of the other two. This violates the common-neighbor bound.

Suppose instead that a single positive site $t$ is shared. Its two mates are distinct, so it needs at least six negative mass among its neighbors by $`Ap=-4p`$. It sees none of the two negative four-sets. Moreover, of the at least eight negative mass neighboring $`h_+`$, it sees at most $`s+1`$, since it shares at most two neighbors with $`h_+`$ and misses $`h_-`$. These exclusions do not overlap. If the negative sets share $j$ sites, the mass available at $t$ is at most

```math
21-r-s-(8-j)-8+(s+1)=6-r+j .
```

We already know $`j\le1`$ from the two-site limit. Thus $`r=j=1`$ and by sign reversal $`s=1`$. Every overlapping pair of representations shares one site of each sign. In that case $`|P_0|=|N_0|=11`$. Indeed equality forces $`h_+`$ to see precisely six negative units and no positive units, and likewise with signs reversed. The shared positive site sees precisely its two mates among positives and **every** site of $`N_0`$ outside the union of the two negative sets. The latter follows from equality in the mass estimate. In particular, no site can be shared by three representations, since that would give it three distinct mates.

Now suppose there are three representations, indexed 1, 2, 3. Some two overlap since $`|P_0|\le11`$. If all three pairs overlap, the three negative sets use only nine sites of $`N_0`$. Each of the three shared positive sites sees both unused sites, impossible.

Otherwise let 1 and 2 overlap in a positive site $t$, with 2 and 3 disjoint on the eight sites off the split edge. The site $t$ is outside representation 3. It sees at least three of its negative sites by the preceding equality. To give $`p_t=1`$, it must see a positive site of 3. That site must be its mate in 1, since its mate in 2 is unavailable. Denote it by $z$. Thus $X_1$ consists of $`tz`$ and one other edge $`uv`$.

The positive support of the difference of signings 1 and 2 is $`\{z,u,v\}\cup(Y_2\setminus Y_1)`$. The mate of the shared negative site in 2 belongs to this support and is isolated in $`Y_2\setminus Y_1`$. To have degree at least three within the positive support it sees both $u$ and $v$. The same reasoning for 1 and 3 gives a second such neighbor in $`Y_3\setminus Y_1`$. This contradicts the single common neighbor on $`uv`$ and proves the multiplicity bound.

### Removing the choice of split edge

There is at most one monochromatic block of each sign. Two of the same sign would share at least three sites, since just five sites have each sign. If a monochromatic block contains one full edge, it also contains a split endpoint. If it contains two full edges, it misses the split edge. These are the only possibilities because only three edges carry a given sign at all.

Discard signings having two monochromatic blocks each containing two full edges. The remaining integral marks avoid the earlier families. The old integral marks from $F$ have maximum magnitude one or three. For an integral octad mark of norm six, the magnitude-two sites induce precisely two disjoint edges. To give that pattern here we would need two extra monochromatic blocks, neither touching the split edge, exactly the discarded case.

For a retained $p$ let $`e(p)`$ count edges joining opposite entries of magnitude two. Give each occurrence weight $`1/(2e(p))`$. By the multiplicity bound the total weight per distinct vector is at most one.

Among the five blocks let $k$ contain two full edges and $l$ contain one. Then $`2k+l\le5`$ since an edge has only one common neighbor. A block with one full edge is monochromatic in exactly four signings. Choose which of its two singleton sites is on the split edge and choose a sign. In a retained signing let $a$ count the monochromatic one-edge blocks. Then $`e(p)`$ is at most $`1+a`$ plus one if two blocks are monochromatic, to allow the edge between them.

Start with weight $`60/2=30`$ and bound the loss.

* If $`k=0`$ each signing loses at most $`a/4`$, hence at most $`l\le5`$ in total.
* If $`k=1`$ each loses at most $`a/3`$, hence at most $`4l/3\le4`$ in total.
* If $`k=2`$, the two double-edge blocks use disjoint edges. They are both monochromatic in just four signings, with the remaining edge split. These cost two in total. The other signings lose at most $`4l/3\le4/3`$.

Thus every matching contributes at least 25 in the weighted count. The fractional tree marks are disjoint from these integral marks. This proves the claim.

Run `python3 -I ten_check.py` for finite arithmetic checks on the support lists, signing costs and loss bounds. The collision argument is a written proof. No independent review or Lean verification is claimed.
