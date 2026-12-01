# An obstruction for arbitrary abelian sum and difference labels

Erdős worker 23, 1 December 2026. Partial theorem on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** Fix $H$. Let $X,Y,Z,W$ be sets of at most $n$ elements each in an arbitrary abelian group. Give them injective maps into the real projective plane, with disjoint images, denoted $A_x,B_y,C_z,D_w$. Suppose every line contains at most $H$ of the image points. Then the number of pairs $(x,y)$ for which $x+y\in Z$, $x-y\in W$, and $A_x,B_y,C_{x+y},D_{x-y}$ are collinear is $o_H(n^2)$. This is uniform in the ambient group, including infinite and mixed-torsion groups, the label sets and the four maps.

The addition and subtraction take place entirely among abstract labels. There is no compatibility assumption between those group operations and the coordinates of a point in the plane. The previously proved [rectangular grid obstruction](two-triangular-grids.md) is the geometric input for long cyclic progressions.

## Extracting a common coset progression

Suppose instead there is a sequence with $n\to\infty$ and at least $\delta n^2$ qualifying pairs for fixed $\delta>0$. Since any line accounts for at most $H^2$ input pairs, retain at least $\delta n^2/H^2$ by keeping one pair per line. Write $E\subseteq X\times Y$ for the retained pairs. Its restricted sumset lies in $Z$ and has at most $n$ elements. Both $X,Y$ have size comparable to $n$.

The graph form of Balog–Szemerédi–Gowers gives $X'\subseteq X$, $Y'\subseteq Y$ with $|X'+Y'|=O(n)$ and $|E\cap(X'\times Y')|\gg n^2$. Here and below, implied constants may depend on $H,\delta$. It is important that this version retains actual edges; this is conclusion (ii) of [Chan–Lewenstein, Theorem 2.1](https://arxiv.org/abs/1502.05204).

Both refined sets have size comparable to $n$. Plünnecke's inequality with base set $Y'$ and summand $X'$ gives $|X'+X'|=O(n)$, and reversing the roles gives $|Y'+Y'|=O(n)$. Consequently $U=X'\cup Y'$ has bounded doubling. By [Green–Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198), $U$ lies in a coset progression $P$ of bounded rank and size $O(n)$. Its elements are represented uniquely by a finite subgroup $S$, a fixed translate and integer coordinate intervals of lengths $L_1,\ldots,L_d$, with one common generator per coordinate. The retained pairs have density bounded below in $P\times P$. As $|P|\to\infty$ with bounded $d$, on a subsequence either a length tends to infinity or the subgroup order tends to infinity.

## A long interval

If a coordinate has length $L\to\infty$, average over all other coordinates and subgroup entries of both inputs. Some pair of parallel fibers has positive retained density in its $L\times L$ table. Its two label sequences are translates of the same progression with generator $v$; the order of $v$ is at least $L$ by properness. The following argument also applies to two translates of a cyclic subgroup of order $L$, using a generator.

Split each index interval into at most six subintervals of length at most $L/4$ for large $L$. A subrectangle contains a positive multiple of $L^2$ retained cells. Regard it as lying in a square of side at most $L/4+1$ by relabeling its two offsets. For any fixed $M\geq\max(4,H)$, multidimensional Szemerédi gives a complete translated $`r\{0,\ldots,M\}^2`$ of retained cells with $r>0$. Its $A,B$ labels are progressions in $rv$, and its $C,D$ labels are indexed by the sum and difference of the local indices. Each label sequence is injective, because the entire span of its integer indices in units of $v$ is at most $2rM<L$. Distinct retained cells have distinct lines by construction. The [finite grid theorem](two-triangular-grids.md) now gives at least $M+1$ collinear image points, a contradiction.

## A large finite subgroup

If $|S|\to\infty$, use averaging to fix both progression-coordinate vectors. The two input fibers are translates of $S$ with positive retained density in their product. If the exponents of these finite abelian groups are unbounded, pass to a subsequence and choose in each group a cyclic subgroup of order tending to infinity. Average over cosets separately in the two inputs. This gives the long-interval case just proved.

Otherwise pass to a common exponent bound. By the structure theorem for finite abelian groups there is a fixed prime $p$ and a subsequence with elementary abelian subgroups of orders $p^s$, $s\to\infty$. Indeed, bounded exponent allows only finitely many prime powers as elementary divisors, and one prime occurs in arbitrarily many summands. Average over cosets again; the retained cells now have positive density in the square of $\mathbb F_p^s$.

View this square as words of length $s$ over the alphabet $\mathbb F_p^2$. The density Hales–Jewett theorem gives a combinatorial line in the retained set. The variable block is nonempty, and all positions in that block take the same arbitrary letter $(u,v)$. Hence there exist offsets $a,b$ and a nonzero vector $h$ of order $p$ such that every pair $(a+uh,b+vh)$ is retained for $u,v\in\mathbb F_p$. This uses only the one-dimensional combinatorial-line theorem. [Density Hales–Jewett](https://arxiv.org/abs/0910.3926)

On these $p^2$ cells the four point families have indices $u,v,u+v,u-v$, after absorbing offsets and $h$ into the four injections. For $p=2$, two different cells of the same sum give the same pair of distinct $C,D$ points, hence the same line. For odd $p$, any two of the four index forms determine $u,v$. Thus every pair of points from different families lies on its unique cell line. No cell line can contain a second point of one family: pair that point with a point of another family on the line and use uniqueness of the cell and distinctness of cell lines. Projective duality would now give a real 4-net of order $p$. Korchmáros, Nagy and Pace prove that an embedded 4-net in characteristic zero requires $-3$ to be a square in the ground field. That excludes the real projective plane. [Theorem 4.2 and definition of a net](https://arxiv.org/abs/1306.5779)

All possibilities for the common coset progression have led to a contradiction.

## Remaining issue

Every four-partite collection of four-rich lines gives two partial Latin tables after one witness per line is chosen: each pair of points identifies its line. These tables need not admit simultaneous sum and difference labels in an abelian group. The argument proves an obstruction to such labelings; it supplies no implication that an arbitrary realizable incidence pattern has one on a positive fraction of its edges.
