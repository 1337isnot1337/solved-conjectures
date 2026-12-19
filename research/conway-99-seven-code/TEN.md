# Arbitrary induced subgraphs on 89 or 90 sites

[The code](README.md) · [First eight deletions](INDUCED.md) · [Exact decoder](induced.py) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Theorem, 12 December 2026.** Given just a simple graph on $`n=89`$ or $90$ vertices, the following procedure tests whether it is an induced subgraph of a Conway graph. Every positive answer gives a unique extension up to the ordering of the deleted sites. The pointwise stabilizer of the given graph in the extension is trivial. No passing input has been found here.

Write $`d=99-n`$ and use
```math
\Delta=12I+2J-A^2-A,\qquad b_i=14-\deg_A(i).
```

1. Use the two real Gram tests of [the preceding proof](INDUCED.md).
2. If $`b_i=1`$ for some $i$, border $A$ by column $`\Delta_{\cdot i}`$ and the same row, with new diagonal entry zero. Repeat on this larger input, using [the preceding theorem](INDUCED.md) upon reaching 91 sites.
3. Otherwise restrict $`\Delta`$ to the indices with $`b_i=2`$. Require **real rank $d$** and a **connected graph of nonzero off-diagonal entries** on those indices. These are the final tests.

We first prove that step 2 always produces a simple graph after step 1. Then we prove necessity of step 3, including an obstruction to a bipartition when ten sites are missing. Finally, at these ranks the root system in step 3 determines binary incidences to the missing sites.

## Splitting off all unit vectors

Keep the [real completion](INDUCED.md#real-completion)
```math
F=\begin{pmatrix}A&B\\B^\mathsf T&C\end{pmatrix}
```
and the notation $`z=\mathbf1_d`$, $`x_i`$ the rows of $B$ regarded as vectors, $`L=\langle z,x_i:i\le n\rangle_{\mathbb Z}`$. Here $L$ is integral, $`C L\subseteq L`$ and $`v^2\equiv v\cdot z\pmod2`$ on $L$. Also $`v^\mathsf T C v`$ is even for all $`v\in L`$. Indeed $`z^\mathsf T C z=14d-\sum b_i`$ is even, and
```math
x_i^\mathsf T C x_i=b_i-\deg_A(i)+2e(N_A(i))
```
is even by the mixed equation. Integrality and polarization suffice on the rest of $L$.

A unit vector $`v\in L`$ may be signed to have $`\gamma=v\cdot z>0`$, an odd integer at most three. Write $`a=Bv`$. Then by the real completion equations,
```math
\sum_i a_i(a_i-1)+\left\|Cv-\frac{z-v}2\right\|^2
=12+2\gamma^2-14\gamma+(d+1-2\gamma)/4 .
```
All $`a_i`$ are integral. At $`\gamma=3`$ the right side is negative. Hence $`\gamma=1`$ and the right side is at most $`9/4`$. Projecting the squared norm on $v$ bounds the square of the even integer $`v^\mathsf T C v`$ by $`9/4`$, so it vanishes.

All the distinct positively oriented units are orthogonal. Split them off simultaneously, using an orthogonal change of coordinates that fixes $z$ and takes them to initial coordinate vectors. This is possible because their pairings with $z$ are all one. Adjoin their rows and columns to the visible matrix. This new visible block $`A'`$ is integral, symmetric and zero-diagonal. All residual contact rows $`x'_i`$ and the residual ones vector $`z'`$ belong to the remaining unit-free summand of $L$, since the added rows are obtained by projecting $Cv$.

Write $e$ for the remaining number of hidden sites, $`b'_i=14-\sum_j A'_{ij}`$, and $`y'=C'z'`$ for the row sums of the remaining hidden block. The row sums, diagonal equations, and evaluation of the hidden block equation on $`z'`$ give
```math
b'_i=x'_i\cdot z'=\|x'_i\|^2+\sum_j A'_{ij}(A'_{ij}-1),\qquad
\sum_i b'_i(b'_i-2)=2e(e-8)+e/4-\|y'-z'/2\|^2.
```
The latter equation does not require binary entries. Each $`b'_i`$ is zero or at least two. If $`A'`$ has a nonbinary entry, both its endpoints have $`b'_i\ge4`$, since then $`x'_i`$ cannot vanish and its squared norm is at least two. If any units were split off then $`e\le9`$. The budget is too small except possibly for $`e=9`$ with both endpoint values four. But then $`\|x'_i\|^2=2`$ and $`\|z'-2x'_i\|^2=9-16+8=1`$, a contradiction. So $`A'`$ is binary.

In particular if $`b_i=1`$ we can split off $`x_i`$ first. Its visible column is exactly $`\Delta_{\cdot i}`$. The larger simple graph is still a restriction of a real completion and any actual graph extension must include this column, since $i$ has a unique missing neighbor. This proves the reduction and preserves the uniqueness assertion.

## What the visible pairs must do

For this section assume a true graph extension with $`d=9`$ or $10$ and no $`b_i=1`$. Call the $d$ hidden sites $W$ and write $`y_i`$ for their degrees within $W$. Let $R$ be the simple graph on $W$ whose edges are the labels of visible sites with $`b=2`$, the label of a site being its set of neighbors in $W$. A label of size two occurs at most twice and any label of size at least three occurs at most once, since distinct vertices have at most two common neighbors. Call labels of size at least three large.

For $`i\in W`$ the total excess at $i$ is
```math
q_i=\sum_{X\ni i,\ |X|\ge3}(|X|-2)
=2(d-8)-\sum_{j\sim_W i}(y_j-1).
\tag{2}
```
Indeed $`(B^\mathsf T Bz)_i=12+2d-y_i-\sum_{j\sim_W i}y_j`$ and $`14-y_i`$ visible sites see $i$. This bounds every $`y_j`$ by $`2(d-8)+1`$, using a neighbor of $j$ when $`y_j>0`$. At least $`14-y_i-q_i`$ visible pair labels contain $i$.

At nine sites this gives at least nine occurrences, so $R$ has minimum degree five, is connected and contains a triangle. At ten sites it gives at least five occurrences, so the minimum degree is three. If $`\deg_R i\le4`$ then
```math
y_i-\sum_{j\sim_W i}(y_j-1)\ge2.
```
Thus $i$ has at least two neighbors of degree one in $W$. Such leaves cannot serve two different vertices, and none is itself of degree at most four in $R$. So at most three sites have $`\deg_R i\le4`$. A smallest component of a disconnected $R$ would contain four or five sites, all of degree at most four. Hence $R$ is connected. A bipartition could only have sizes five and five, since otherwise the larger side would have at least six vertices of degree at most four.

## No bipartition at ten sites

Suppose $R$ is bipartite with sides $`U,V`$ of size five. For each $`i\in W`$ let $`p_i`$ be its degree within its side in the **hidden graph $C$**. Write $`u_i,v_i`$ for the counts of non-returning length-two walks in $C$ from $i$ ending on the same and opposite side respectively. Among the other four sites on its side, all the required common neighbors with $i$ outside $W$ are supplied by large labels, since pair labels go across. Their count with multiplicity is $`8-p_i-u_i`$. Subtract this count from $`2q_i`$ in (2). If $`o_i(X)`$ counts the members of $X$ on the opposite side from $i$, the resulting identity is
```math
D_i=p_i-u_i-2v_i
=\sum_{X\ni i,\ |X|\ge3}(|X|-3+o_i(X))\ge0.
\tag{3}
```

Every hidden edge $ij$ crossing the partition is isolated in $C$. Indeed $`v_i\ge p_j`$ and $`v_j\ge p_i`$ force $`p_i=p_j=0`$ and then $`u_i=u_j=v_i=v_j=0`$. In each side the internal graph has maximum degree at most two. If $`p_i\ge3`$, each neighbor $j$ must have $`p_j\ge p_i-1`$ by (3). But $`p_i\ge u_i=\sum_{j\sim i}(p_j-1)`$ then forces $`p_i=3`$ and all three neighbors to have degree two. The other neighbor of each of those three must be a leaf by the same inequality, impossible on five vertices. This also shows on each side
```math
\sum_i D_i=\sum_i p_i(2-p_i)=\#\{i:p_i=1\}\le4 .
```

A large label meeting both sides can only be a triple with a singleton on one side. Indeed any mixed label of size at least four has a member contributing at least three on the right of (3), although $`D_i\le2`$. The singleton of a mixed triple spends two, hence is the center of an isolated three-vertex path in its side, with two leaf neighbors. Those leaves have $`D=0`$. Thus the three sites of this path have spent all of (3), and any large label also joining them to one of the remaining two sites on their side must be a triple contained in this side. There are twelve incidences to supply between the path and these two sites, two per pair. A triple supplying such incidences supplies two of them and uses up one pair inside the path or inside the two sites. The path pairs have only three slots in total (one each) and the last two sites at most two. This allows at most ten incidences, a contradiction.

Thus all large labels are on one side each. A label of size at least five spends at least ten in (3) on its side, impossible. A quadruple spends four, forcing two disjoint edges and a fifth isolated site on that side. Its members are the endpoints of the edges. With no quadruple on a side, all $`D_i`$ there vanish. Its internal graph then has no leaves and is empty or a cycle on three, four or five vertices with the rest isolated. For a cycle of length $l$ the total excess on that side is $`20-2l`$ by (2), with $`l=0`$ for the empty graph. It must be a multiple of three, leaving only $`l=4`$.

Consequently each side has four regular sites and a fifth site called its isolate, referring only to the graph within that side. The only possible crossing edge in $C$ is between the isolates. Write $`\epsilon`$ for its indicator. Each side has one of two forms.

* **Cycle.** The four regular sites induce a square. Opposite pairs already have two common neighbors. Thus the four large labels are the four triples consisting of the isolate and one edge.
* **Matching.** The four regular sites induce two disjoint edges. The quadruple uses one common neighbor for every pair in the four, exhausting the adjacent pairs. The other large labels are the four triples consisting of the isolate and one endpoint of each edge.

Every pair of regular sites on opposite sides, and every isolate paired with a regular site on the other side, occurs twice as a pair label, since there is no hidden edge, common hidden neighbor or large label meeting such a pair.

Let $t$ have signs $`+1`$ on $U$ and $`-1`$ on $V$, and put $`w=Bt`$. Only the large labels support $w$, with values $`\pm3`$ or $`\pm4`$ according to size and side. The mixed equation gives
```math
Aw=-w-BCt .
\tag{4}
```
For a regular site the entry of $Ct$ is its side sign times its internal degree, and for an isolate it is minus its side sign times $`\epsilon`$.

* With a cycle in $U$ and a matching in $V$, each of the 32 visible pair sites joining regular sites has $`(BCt)_i=1`$. By (4) modulo three each must be adjacent to the unique quadruple site, which has only ten visible neighbors. Interchanging sides handles the reverse case.
* With two matchings, use the eight pair sites joining a regular site in $U$ to the isolate in $V$. Each has $`(BCt)_i=1+\epsilon`$. At $`\epsilon=0`$ reduction modulo three forces all eight to see the quadruple on $V$. That quadruple and the isolate would have eight common neighbors. At $`\epsilon=1`$ all eight must see the quadruple on $U$. But the quadruple and each of its four regular sites already have their unique common neighbor at the mate of that regular site.
* With two cycles and $`\epsilon=0`$, the pair of a regular site in $U$ and the isolate in $V$ gives $`(BCt)_i=2`$, impossible modulo three. With $`\epsilon=1`$, use a large triple on $U$. At this site $`w_i=3`$ and $`(BCt)_i=2+2-1=3`$. Thus it must see at least two triples on $V$. It already has the isolate on $U$ as a common neighbor with the isolate on $V$, and every triple on $V$ gives another, impossible.

This exhausts the cases. Accordingly the unsigned incidence rows $`e_i+e_j`$ for $R$ span all of $`\mathbb R^d`$ since a vector in their kernel would alternate along edges of a connected nonbipartite graph. Their Gram matrix has connected nonzero pattern since incident edges have positive inner product. Repetitions preserve both conclusions. This proves necessity of step 3.

## Recovering the coordinates

Now assume the tests pass and there is no $`b_i=1`$. In a real completion the norm-two $`x_i`$ generate an integral root lattice $P$ of rank $d$. It is irreducible by the connectivity test. The [simple-root calculation](INDUCED.md#many-roots) applies with $d$ simple roots. The only diagrams are a path or a tree with arms $`1,1,d-3`$, since $`1,2,d-4`$ already fails the strict inequality at $`d\ge9`$. Thus $P$ is $`A_d`$ or $`D_d`$.

Since every generating root has pairing two with $z$, we have $`z/2\in P^*`$ of squared norm $`d/4`$. In the dual of $`A_d`$ squared norms have denominators dividing $`d+1`$, by projecting integral vectors onto the sum-zero hyperplane on $`d+1`$ sites. This excludes both $`d=9`$ and $`d=10`$. In the dual of $`D_d`$ the entries are all integral or all nonintegral halves. Hence $`z/2`$ must consist of signed halves, and sign changes make $z$ all ones. All $`x_i`$ belong to $`P^*`$ by their mutual integrality with the generators. Their squared norms are integers, impossible for the nonintegral halves since the sum of $d$ odd squares is $d$ modulo four. Thus all rows of $B$ are integral and binary by $`x_i^2=x_i\cdot z`$.

Now $`D_d\subseteq L\subseteq\mathbb Z^d`$. If $`L=\mathbb Z^d`$ then $C$ is integral. Otherwise $`L=D_d`$, which requires $`d=10`$ since $`z\in L`$. As [at eight sites](INDUCED.md#the-missing-block), the only alternative to an integral $C$ has nonintegral halves in every entry. This would give $`s=\mathop{\mathrm{tr}} C^2\ge25`$. But $`s^2/10-s\le\|Cz\|^2-s\le40`$ by the budget (1), so $`s<26`$ and $s$ is even. Therefore $C$ is integral and the full matrix is simple. As before the dual of the lattice $P$ has the signed coordinates as its only unit vectors, so the binary realization is unique up to permutation. Indeed the pairs in any binary realization span a sublattice of $`D_d`$ of the same determinant, and hence give exactly $`D_d`$. The block $C$ is determined by the mixed equation since $B$ has full column rank.

## A short decoder

The graph $R$ of labels always has a triangle in the cases above. At eight sites [all 28 pairs occur](INDUCED.md#decoding-and-checks). At nine sites use the minimum degree. At ten sites let $m$ be the number of visible pair sites. The budget (1) gives
```math
2m=90+\sum_{j\in W}(y_j-1)^2+\sum_{i:b_i\ge3} b_i(b_i-3)\ge90,
```
so $R$ has at least 23 edges. If it were triangle-free, a shortest odd cycle would have length $`l=5,7`$ or $9$ and no chord. A site outside it has at most two neighbors on it, since three or more gaps would all have length at least two and some odd gap would give a shorter odd cycle through the site. The remaining $`10-l`$ vertices induce at most $`\lfloor(10-l)^2/4\rfloor`$ edges by the triangle-free bound (sum the upper bound $`10-l`$ on degree sums over edges and use Cauchy). Thus at most $`l+2(10-l)+\lfloor(10-l)^2/4\rfloor\le21`$ edges are possible.

Find three pair sites $`i,j,k`$ with mutual products one whose three columns of $`\Delta`$ add to an even column. A triangle has this property. Three incident pairs at a common site, the only alternative, have four distinct endpoints with odd multiplicities. An edge of $R$ leaving those four sites exists by connectivity and has odd pairing with the sum, impossible. Thus
```math
(\Delta_{\cdot i}+\Delta_{\cdot j}-\Delta_{\cdot k})/2
```
is the full visible column of one hidden site. Whenever a visible pair meets just one known hidden site, subtract that column from the corresponding $`\Delta`$ column to recover the other one. Connectivity suffices to finish. Solve for $C$ over the rationals, and check every entry and pair equation of the resulting full adjacency.

The [decoder](induced.py) checks the two real Grams exactly. For nine and ten sites it performs the constructive last step directly, using the full graph check to reject unsuitable inputs. This also implements the previous eight-site decoder. The proof has no reliance on enumeration or on a symmetry assumption. These conclusions have author checks only, with no independent mathematical review or Lean verification.
