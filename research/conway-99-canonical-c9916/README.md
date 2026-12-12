# Four grids through every point if all squares are covered

This is a partial, computer-assisted obstruction for [Conway's 99-graph problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352). It does not decide existence. It uses no graph automorphism, lattice-minimum assumption or Lean verification. The derivation and the supplied certificates have not been independently reviewed.

**Strongest conclusion.** [The two- and three-grid calculations](more-grids.md) together with the earlier cases below prove that full square coverage forces four or more grids through every point and at least 44 in total. A graph with at most 43 grids therefore admits the first five exterior degree distributions of the linked square selection, in the sense that one of those five occurs. The four-grid case at a root and the unrestricted graph remain open here.

**Proposition.** Suppose a strongly regular graph with parameters $`(99,14,1,2)`$ has the property that every induced square lies in a triangular prism. Then each point belongs to an induced three-by-three rook graph. In particular there are at least 11 such grids. Equivalently, a point outside all grids forces an uncovered square somewhere in the graph.

The relevance to canonical generation is that any instance with a point outside all grids can start with an uncovered square. By [Zhang's square selection](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md), this permits the first five exterior degree distributions there. See [source notes and scope](SOURCES.md).

**Extension.** [The one-grid calculation](one-grid.md) excludes a vertex on exactly one grid as well. Full coverage therefore forces at least two grids at every point and at least 22 grids overall.

## Check

Run `python3 faces.py` in this directory with NumPy installed and Python assertions enabled. The [checker](faces.py) reconstructs all matrices and reads [integer multipliers](proofs.json.gz). The expected counts are 101 direct, 4 using signed inequalities and 6 using the wing equations, the last group requiring 364 joint cases in addition to one common six-cycle check. No optimizer is needed to verify these certificates. The search for separating multipliers used floating-point linear programming. Only exact inequalities enter the proof.

## Root diagram

We follow Yongxian Zhang's [covered-root equations](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99-involution/uncovered-squares/covered-root/Theorem.md), [permutations and certificates](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/covered-spread.md) and [three-wing argument](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/covered-square.md). We give the details to specify the signed inequalities and the coupling between two different systems of counts.

Write $A$ for adjacency, so $`A^2+A=12I+2J`$. Every edge belongs to exactly one triangle. Two nonadjacent points have exactly two common neighbors, necessarily nonadjacent. A square is covered if and only if the third points of the triangles on some two opposite sides are adjacent. Indeed these two points form the third matching edge of a prism. Extra edges would violate the unique common neighbor rule.

Suppose $o$ is on no grid. Its neighbors consist of seven matched pairs called axes. The other 84 points lie in 21 cells $`C_{ab}`$, one point for each choice of two signed parents on distinct axes $a,b$. This follows by taking the other common neighbor of the parents. Each cell point sees exactly one exterior neighbor of each sign of each of its own two axes. For a parent this is its triangle partner. For the opposite sign this is the second common neighbor, the first being the parent.

Each exterior point and its two parents form a square with $o$. Its coverage is precisely an edge in the cell flipping one sign of that point. Thus all four sign pairs are incident to flips. A point with two internal neighbors must see both single flips, by the preceding sign counts. A cell with three edges would give 17 edges on its nine points including the parents and $o$, impossible by [Zhang's nine-point gap](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99-involution/grid-density-gap/README.md). Four give the excluded grid. Thus each cell has two parallel flips. Orient $`a\to b`$ if they preserve sign $a$ and reverse sign $b$. The cells give a tournament on seven axes.

A point of $`C_{ab}`$ for $`a\to b`$ uses its remaining $a$ contact at the opposite sign, and its remaining $b$ contact at the same sign. Hence contacts between distinct intersecting cells must be between two outgoing arcs at their common axis, or two incoming arcs. The other nine exterior neighbors lie in disjoint cells.

For an arc $e$ put $`S_e=C_e\cup\{o\}\cup\{\text{four parents of }e\}`$ and $`v_e=(A-3I)1_{S_e}-\mathbf{1}`$. With $`G=3I-A+J/9`$ we have $`G^2=7G`$, $`(A+4I)G=0`$ and $`v_e=-G1_{S_e}`$. These vectors vanish at the root and its neighbors. On $`x\in C_h`$ put

```math
w_e(x)=v_e(x)=\lvert N(x)\cap C_e\rvert-2[h=e]-[h\cap e=\varnothing].
```

These values are ternary. On its own cell the value is $-1$. On a disjoint cell one can meet at most one point of each matched pair in $`C_e`$, since the pair already shares its signed parent. On another cell meeting $e$ the value is zero for opposite roles, and nonnegative for coincident roles.

Write $`M_{he}=\sum_{x\in C_h} w_e(x)`$. Then

```math
\langle v_h,v_e\rangle=-7M_{he}.
```

At each axis the sum over incident columns vanishes. Indeed the sum of the indicators $`1_{S_e}`$ over incident arcs is $`(A+4I)1_T`$ for the triangle $T$ of that axis, by counting. The incoming and outgoing families are orthogonal to one another by the Gram formula and the opposite-role rule. Thus both sums vanish separately. Neither degree can be one, since the entries on the own cell are nonzero.

## Counting possible rows

The checker enumerates all orientations of the 21 pairs. It sorts indegrees, rejects degrees one and five, and identifies tournaments by all permutations preserving the sorted degrees. It also checks the orbit sizes against the number of admissible labeled tournaments. There are 111 representatives. This is relabeling of the root data only.

Each row $`w(x)`$ satisfies the outgoing and incoming zero sums. By elementary elimination write it as $`Cw_F(x)`$, where $F$ is the set of free coordinates. The checker tries every ternary assignment to them and keeps the rows passing the cell tests above. There is a nonnegative variable for each pair of an owning cell and a retained row. The 21 cell masses are four. The other basic equations are

```math
M_{ij}=\sum_{f\in F} C_{if} M_{fj}\quad(j\in F),\qquad
\sum_x (w_i(x)+7[x\in C_i])w_j(x)=0\quad(i,j\in F).
```

In the first equation use $`v_i=\sum_f C_{if} v_f`$ and the Gram formula. The second is the Gram formula itself. Sums over $x$ here and below are linear in the row-count variables.

## Outgoing permutations and signed inequalities

Take an axis $a$. An exterior edge $xy$ between an outgoing cell at sign $+$ and another at sign $-$ completes the square $`a^+,x,y,a^-`$. Its opposite edges $xy$ and $`a^+a^-`$ cannot cover the square, since the cap of the latter is $o$ and $x,y$ have no common parent. Consequently the internal mates of $x,y$ are adjacent. The entire two-point positive half of each outgoing cell links to the negative half of a single other outgoing cell. Unique remaining contacts make this a fixed-point-free permutation of outgoing arcs.

For any cycle of that permutation, the sum of its $v$ columns is zero. Its squared norm is $-7$ times the sum of the corresponding square submatrix of $M$. In each cell of the cycle the $-1$ on the own arc is canceled by the extra outgoing contact within the cycle.

For three outgoing arcs $`i,j,k`$ the permutation is a three-cycle. On each such cell the sign of its tail parent is determined, up to a common reversal, by which of the other two cells carries the extra contact. In cyclic order choose $`s(x)=w_{\mathrm{prev}}(x)-w_{\mathrm{next}}(x)`$ on the three cells and zero elsewhere. For an arc $i$ of this triple put $`u_i=s1_{C_i}`$ pointwise, $`X_i=Au_i`$, and $`D_i(x)=\lvert N(x)\cap C_i\rvert`$.

On $`C_i`$ we have $`X_i=s`$. On the other two cells with $`D_i=1`$ we have $`X_i=-s`$. Wherever $`D_i=0`$ or $`D_i=2`$ in the exterior, $`X_i=0`$ because two contacts must have opposite tail signs. Let $f$ denote these fixed values, extended by zero on the remaining positions $B$ where $`D_i=1`$. On $B$ the unknown value has absolute value one. Since $`v_j`$ vanishes off the exterior and $`(A+4I)v_j=0`$, we obtain for every arc $j$

```math
\left\lvert\sum_x (f(x)+4u_i(x))w_j(x)\right\rvert
 \le \sum_{x\in B}\lvert w_j(x)\rvert .
```

Both signs of this inequality are linear in the row counts. The checker uses all such triples for the signed cases.

## Coupling a source axis to its three wings

Each remaining tournament has a source axis. Write its triangle as $`o,b,c`$ and take the three wings of 12 other neighbors of each triangle vertex. There are 60 far vertices outside this set of 39. Between any two wings is a perfect matching, since a point of one wing and the other root have two common neighbors including the first root. Within each wing is a matching.

Call the wings $`U,V,Z`$ respectively. The six axes of $U$ label the other six axes at $o$. Identify $V$ and $Z$ with $U$ by the two cross matchings. In each of the six source cells the two flips preserve the source sign. Thus the two sites of $V$ over axis $i$ are mates, as are those of $Z$. The outgoing permutation gives the transfer $`\pi`$ taking the pair $i$ in $V$ to the pair $`\pi(i)`$ in $Z$ via the remaining cross matching. The twists of those matchings are immaterial.

A far vertex has two neighbors of distinct axes in each wing. Write $I,J,K$ for the three unordered axis pairs. A common axis across aligned wings forces matched contacts, since nonmatched sites in the aligned pairs already have the two mates as common neighbors. There can be at most one matching edge among the six selected sites. Indeed any two edges there would be disjoint by the unique triangle on each edge to the far vertex, and would use both contacts in one wing. But coverage of the square with that wing's root requires at least one of those contacts to have its triangle partner with the far vertex in the cell formed by the two wing axes. All four sites of that cell are far, since the two axes do not include the root triangle. Therefore

```math
\lvert I\cap J\rvert+\lvert I\cap K\rvert+\lvert\pi(J)\cap K\rvert\le1 .
```

For each wing every pair occurs four times among the 60 words. For two wings and a chosen axis in each, the number of words using both axes is two if directly matched, six if matched through the third wing and eight otherwise. To see this, start with two common neighbors for each of the four site pairs. In the directly matched case the two matched pairs each contribute one far neighbor and the two nonmatched pairs contribute none. In the indirect case the two sites in the third wing consume two of the eight incidences. The direct and indirect cases are disjoint since the permutation has no fixed point.

The following equality is the key coupling. Number the source arcs $`e_i`$ by their other endpoint. The far vertex lies in cell $I$ and its two other wing pairs count exactly its contacts with the source cells. Hence

```math
w_{e_i}=[i\in I]+[i\in J]+[i\in K]-1 .
```

The sum of these entries on each cycle of $`\pi`$ is zero by the outgoing cycle identity. We split a far row variable into one variable per word with the same $I$ and the same six entries. A row with no such word is impossible. The 24 near sites in the six source cells have no word. Their extra outgoing contact must be on the predecessor or successor arc. In cycles longer than two exactly two points of each cell use its successor. We impose all the row and word equations on these same variables.

The checker takes every derangement of the six axes up to automorphisms of the directed diagram and inversion, the latter exchanging $b,c$. It checks that the orbits partition all 265 permutations without fixed points. A single six-cycle admits the same relabeling for every diagram. Its 1,053 words already contradict their pair margins, as in Zhang's calculation. We include a separate integer certificate for this. The remaining 364 cases use the joint system.

## Reading a certificate

For equations $`Mn=b`$, inequalities $`Ln\le0`$ and $`n\ge0`$, the stored coefficients $`u,v`$ satisfy

```math
v\le0,\qquad u^tM+v^tL\le0,\qquad u^tb>0 .
```

Multiplying by $n$ gives a contradiction. An empty required cell needs no multipliers. The checker bounds each integer multiplier in absolute value by $`10^{11}`$, and both the number of terms and entry magnitudes by 2,000 in every dot product involving them. The absolute sum is below $`4\cdot10^{17}`$, within signed 64-bit arithmetic. This completes the exclusion of a point on no grid under full coverage. It neither constructs a graph nor excludes graphs containing uncovered squares.
