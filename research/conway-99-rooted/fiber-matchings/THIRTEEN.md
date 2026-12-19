# A modular obstruction at thirteen missing positions

[Completion problem](BRIDGE.md) · [Twelve positions](TWELVE.md) · [Exact checker](thirteen.py) · [Source notes](SOURCES.md#row-recovery)

**Research claim, 12 December 2026.** For $t=13$ the default rational completion of any compatible family has an integral row on the missing positions. Adding this row reduces to the [87-row extension](TWELVE.md). This is an extension theorem for given data. Existence of the input is open here.

Use $B,C,D,K,W,b,y$ as in [the rational completion](BRIDGE.md#compatible-rows-and-the-rational-completion). The default choice $`C|_K=3I`$ will matter. Suppose that every row of $C$ has a fractional entry. Then the finite group

```math
G=(C\mathbb Z^{13}+\mathbb Z^{13})/\mathbb Z^{13}
```

has full support, meaning that every position is nonzero in some word. The sum on each support of a row of $B$ is zero in $`\mathbb Q/\mathbb Z`$ for every word. In particular no row of $B$ has weight one. We count its supports with multiplicity.

## A test on all integer representatives

The following holds for arbitrary $t$. If $`z/q=Ck-l`$ for integral vectors $z,k,l$ and a positive integer $q$, put $`s=\sum z_i`$ and $`L=\sum z_i^2`$. We have

```math
Bz\equiv0,\qquad s\equiv L\equiv0,\qquad
w^{\mathsf T}z\equiv0\quad(w\in K\cap\mathbb Z^t)
\pmod q .
```

Indeed $BC$, $`C\mathbf1`$ and $`C^2+C`$ are integral and $`qCk`$ is integral. These imply integrality of $`q\lVert Ck-l\rVert^2`$. The last congruence follows from $`Cw=3w`$. For any two such numerators at the same denominator, their dot product is zero modulo $q$ by the same expansion of $C^2$.

Furthermore

```math
49L+8s^2+tq^2\ \ge\ 58q\lvert s\rvert . \tag{1}
```

Negate $z$ if needed to have $`s\ge0`$. Set $`H_0=\mathbf1^{\mathsf T}Bz`$. Then

```math
\tfrac{49}4 L+2s^2=\lVert Bz\rVert^2+\lVert Dz\rVert^2
\ge q H_0+\tfrac1t\left(\tfrac{29}2 s-H_0\right)^2
\ge\tfrac{29}2qs-\tfrac t4 q^2 .
```

The first inequality uses that each entry of $Bz$ is a multiple of $q$ and that $`D\mathbf1=(29/2)\mathbf1-B^{\mathsf T}\mathbf1`$. The last minimizes a quadratic in $H_0$.

In `passes` we take the residues of each multiple from one to $`\lfloor q/2\rfloor`$ in descending order. Subtract $q$ from each entry in an initial segment, including the empty segment. Every trial must satisfy (1). This subset of the necessary tests suffices for the exclusions below. We may omit zero coordinates, holding them fixed at zero in these trials. We always use $t=13$ in the checker.

## Incidence bounds

The [support identities](BRIDGE.md#eleven-missing-positions) give

```math
\sum_i b_i(b_i-2)+\sum_j y_j(y_j-1)=130,\qquad W_{jk}\le3\quad(j\ne k).
```

The first sum and the second sum have nonnegative terms. No triple belongs to two different row supports, since two distinct known rows have at most two common neighbors.

Write $`h=B\mathbf1_V`$ for a set $V$ of size $v$, and put $`Y=\sum_{j\in V} y_j`$. The number $S$ of rows meeting $V$ just once satisfies

```math
\begin{aligned}
S &\ge \sum_i h_i(2-h_i)
=\tfrac{67}4v-2v^2-13+\lVert D\mathbf1_V-\mathbf1\rVert^2
\\ &\ge\tfrac{67}4v-2v^2-13+(Y+v/2-13)^2/13 ,
\\ S&\ge14v-Y-3v(v-1).
\end{aligned}
```

The last estimate counts pairs. In particular $S>0$ for $`1\le v\le7`$. Each nonzero word of $G$ therefore has weight at least eight.

Consider a word of odd prime order $p$ with support $U$ of size $u$. Group its nonzero numerator residues into classes up to sign. Refer to the sites in $U$ as active. Every row with two active sites uses opposite residues. Write $P$ for the number of such rows. If the sign counts of class $i$ are $`a_i,b'_i`$, then

```math
(125u-8u^2-117)/8\ \le P\le 3\sum_i a_i b'_i .
```

For the lower bound take $`h=B\mathbf1_U`$. There are no entries one. Thus $`2P\ge\sum h_i+\sum h_i(2-h_i)`$. In the previous identity with $V=U$ write $`X=D\mathbf1_U-\mathbf1`$. Now $`Y=\mathbf1^{\mathsf T}X+13-u/2`$ and $`\lVert X\rVert^2-\mathbf1^{\mathsf T}X\ge-13/4`$, giving the estimate.

### Assigning residue classes

Let $V$ be a union of unassigned classes in $U$ with $`1\le v\le7`$. Assume at least six sites of $U$ have been assigned. Any row meeting $V$ once uses at least two assigned sites. Suppose that for rows with just two assigned sites there are at most $n_2$ eligible pairs, and with just three there are at most $n_3$ eligible triples. The contribution of these $S$ rows to the budget is at least

```math
3S+5(S-3n_2)_++7(S-3n_2-n_3)_+ ,
\qquad x_+=\max(0,x).
```

Indeed their weights are at least three, four and five successively, costing at least 3, 8 and 15. For $v=6$ or 7 also count the rows with exactly one assigned site. These families are disjoint since opposite residues are in the same class. Each such additional row costs at least three. When $v=6$, the assigned set has six or seven sites, so at least seven rows meet it once. For $v=7$ it has six sites and the lower bound is 16.

The function `cut` tries $`0\le Y\le14v`$, using both bounds on $S$, adding these last charges of 21 or 48 when applicable, and adding $`k((k-1)v+2r)`$ for the degree cost on $V$. Here $`Y=kv+r`$ with $`0\le r\lt v`$, so this is the minimum over integer distributions. The test requires a total at most 130. With $`n_2=n_3=0`$ this is impossible for all seven values of $v$. With $`n_2=0`$ and unrestricted $n_3$ it is impossible for $`2\le v\le6`$. In particular there must be a row expressing some unassigned residue as minus the sum of two or three assigned residues, and two suffice when $`2\le v\le6`$.

## Ruling out order $`p\ge7`$

### At least six in one class

Scale the word to give that class residues $`\pm1`$. Sort the positive magnitudes of the least absolute residues. In `magnitudes` start at six ones and append the last magnitude or a strictly larger value $m$. For a strict increase all unassigned sites have magnitudes at least $m$. In the cut test count the assigned pairs and triples whose magnitudes sum to at least $m$. These upper bounds on $n_2,n_3$ follow from the triangle inequality for least absolute residues. They only decrease as $m$ increases, and both vanish beyond the sum of the last three assigned magnitudes. This makes the recursion finite without assuming a prime bound.

For a full list the prime must exceed twice the largest magnitude and divide the sum of squares. For each such prime `large_class` tries the sign counts by magnitude with $`s\equiv0\pmod p`$. Up to negation we take $`s\ge0`$, breaking ties by at least as many positive as negative ones. Every candidate fails (1) on some trial. In order of weights 8 through 13 the numbers tested are 4, 8, 23, 155, 813 and 10,483.

### Every class has size at most five

For $`8\le u\le11`$ the lower bound gives $`P\ge37`$ while the upper bound is at most 36. Indeed a class of size $n$ contributes at most $`\lfloor n^2/4\rfloor`$ to the sum of products, maximized here by sizes 5, 5 and 1 at $u=11$. The cases $u=12,13$ require at least 29 and 20 pair supports respectively.

At $u=13$ we use one further bound. Subtracting $`\sum b_i=182-\sum y_j`$ from the budget gives

```math
2P-39=\sum_j(y_j-1)^2+\sum_{i:b_i\ge4} b_i(b_i-3).
```

At site $j$ with residue $r$, suppose $m$ sites have residue $-r$. There are at most $3m$ pair contacts there. To bound the number of triple contacts remove $j$ and the $m$ opposite sites. The two partners in a triple have residues paired by $`a\mapsto-r-a`$, an involution with at most one fixed value. Distinct paired groups of sizes $`a\ge b`$ can supply at most $`\min(a,3)b`$ triples since a site pair occurs at most three times and each triple at most once. A fixed group supplies at most $`\binom a2`$. The recursion `matching` maximizes over all partial pairings and at most one fixed group, even ignoring the residues. Write $T_j$ for this upper bound.

Thus the number of contacts of size at least four at $j$, plus $`(y_j-1)^2`$, is at least $`(13-3m-T_j)_+`$, by $`(y_j-1)^2\ge y_j-1`$. Summing these lower bounds must give at most $2P-39$, since each row of size at least four contributes at least its size on the right of the identity. The checker `deficit` and `patterns` use the upper bound on $P$ for this test. They enumerate every partition into sizes at most five and all unordered sign counts. The two largest classes always cover at least seven sites after these tests.

Normalize the majority residues of those two classes to $1,h$ with $h$ unknown. Use a formal pair $`(x,y)`$ to mean $`x+hy`$ at each site. The cut test above applies at every step with at most six sites remaining. We can assign a new whole class whose representative is the negative of the sum at two distinct assigned sites, allowing three sites as well for a single remaining position. The function `symbols` tries every such sum, all remaining class choices, and both possible orientations of the sign counts when they differ and are both positive. Formal zero and formal equality up to sign with an assigned class are impossible. Sorting and removing repeated states only identifies identical multisets with identical remaining choices.

For each resulting list let $x,y$ be its coefficient vectors, padded with zeros where necessary. Put $`a=x^{\mathsf T}x`$, $`b_0=x^{\mathsf T}y`$, $`c=y^{\mathsf T}y`$. We have

```math
a+2b_0 h+ch^2\equiv0\pmod p .
```

There is also a nonzero **integer pair** $`(d,e)`$ with $`d+eh\equiv0\pmod p`$ in the following finite list.

* Take $`(\sum x_i,\sum y_i)`$ if nonzero.
* Otherwise allow every nonzero subset sum of the pairs. This covers every nonzero formal row sum of $B$ on these symbols.
* If all those row sums are formally zero, then $`x,y\in K`$. The congruence with $`w=x`$ at the start gives the additional choice $`(a,b_0)`$.

Consequently $p$ divides

```math
ae^2-2b_0de+cd^2=\lVert ex-dy\rVert^2>0 .
```

Positivity follows from the two initial classes. The function `parameters` factors each such integer and solves the linear congruence. If it vanishes identically modulo $p$, try every $`h\notin\{0,1,-1\}`$ satisfying the quadratic. Discard residue zeros and collisions between classes up to sign. Every remaining candidate fails a test of (1). The replay produces 94,772 formal lists and 15,484 distinct tests of sorted residues and primes. The largest tested prime is 541. Thus no prime divisor of the group order exceeds five.

## Assembling the remaining words

For $`p=2,3,5`$ enumerate nonzero words of order $p$ of weight at least eight. For each higher power $pq$ a word reduces modulo $q$ to the numerator of its $p$-fold multiple. From each preceding sorted representative lift each entry by adding one of $`0,q,\ldots,(p-1)q`$, sorting the additions within equal residues. In all cases test the two scalar congruences and (1). Sorting and multiplying by units preserves membership up to permutation and generator choice. Every unit modulo $q$ lifts to a unit modulo $pq$ when $q$ is a positive power of $p$. Thus retaining one orbit representative loses no possible word. The resulting lists in `small_powers` are shown as strings of thirteen numerator digits.

| Order | Representatives |
| --- | --- |
| 2 | `0000011111111`, `0001111111111`, `0111111111111` |
| 4 | `0000011113333`, `0001111223333`, `0111111333333`, `0111122223333`, `1111111233333` |
| 8 | `0000011117777`, `0113344445577` |
| 3 | `0111111222222` |
| 9 | `0111112788888` |
| 5 | `0001111144444` |

Orders 16, 27 and 25 have no surviving words, excluding higher powers too.

### Ranks and coprime orders

The group killed by $p$ is a linear code over $`\mathbb F_p`$ by taking numerators. Its dimension counts the cyclic factors in the primary part for $p$.

* At two the rank is at most two. A three-dimensional subspace has seven nonzero weights summing to at least 56, while each coordinate contributes at most four, giving at most 52. In rank two the three weights sum to at most 26. The pattern 8, 8, 10 would have two supports intersecting in three sites, violating orthogonality. Thus all three weights are eight and their union has size twelve.
* At three the rank is at most one. Four projective representatives in a plane would have weights totaling 48, whereas each coordinate contributes at most three.
* At five the rank is at most one. A generator matrix of rank two would have two independent columns and hence a word with entries 1 and 2, impossible in the one allowed orbit.

To combine two coprime prime orders $q,d$, fix a representative $z$ of order $q$ and try each permutation of the representative $v$ of order $d$, sorted within equal entries of $z$. The generators may be scaled independently. The sum has numerator $`dz+qv`$ at denominator $qd$ and must pass (1). The function `mixed` finds no combination at 5 and 3. With 5 and 2 the binary support must equal the support of size ten of the quinary word. With 3 and 2 the binary weight must be ten or twelve and the support contained in the ternary support.

Thus in any mixed case the binary part is cyclic. Weight ten has no lift to order four. The ternary order-nine word has the same support as its triple. For binary weight twelve, the table allows a lift to order four only, with the same support or with full support. To cover thirteen positions in the mixed case would therefore require the full-support word of order four.

### A parity condition

Suppose the exponent of $G$ is $`Q=q h`$ with $`q\ge2`$ a power of two and $h$ odd. Put $`M=QC`$, an integral symmetric matrix. The reduction of $`Ma\bmod q`$ as $a$ ranges over integral vectors gives exactly the numerators of the binary primary group at denominator $q$, since multiplication by $h$ kills the odd part and permutes this primary group. For $`v=Ma\bmod q`$,

```math
\lVert v\rVert^2/q\equiv
\lVert Ma\rVert^2/Q
=a^{\mathsf T}\big(Q(C^2+C)-M\big)a
\equiv a^{\mathsf T}Ma\pmod2 .
```

The quotient on the left is independent modulo two of the lift of $v$, and $h$ is odd. The last form over the binary field is linear in $a$ and depends only on $`Ma\bmod2`$. When $M$ has rank one modulo two this form takes value one on the unique nonzero image vector, since a nonzero symmetric rank-one matrix there is $`uu^{\mathsf T}`$.

The full-support word of order four has even squared norm divided by four, as do all order-four entries reducing to binary weight eight. These parities are invariant under odd unit scaling. Thus the full-support word in the mixed case is impossible. A cyclic binary group alone cannot have full support either. An odd primary group alone also has a missing site by the table.

### Two binary factors

It remains to combine two cyclic factors of orders $`q\ge d`$, each a power of two. Their generators reduce modulo two to two independent weight-eight words. Two factors of order two cover only twelve sites. At orders 4 and 2 the image of $M$ modulo two has rank one and the order-four generator reduces to weight eight, contradicting parity. At orders 8 and 8 both order-eight patterns have odd squared norm divided by eight. The three nonzero image vectors would all give value one for a linear function, again impossible.

This leaves $`(q,d)=(4,4),(8,2),(8,4)`$. In `binary`, choose the generator representatives $`z,v`$ as above and try all relative permutations up to equal coordinates. Require full support and weight eight for the two reductions and their sum. For every mixed combination form

```math
r=az+b(q/d)v \pmod q,\qquad 1\le a\lt q,\quad 1\le b\lt d .
```

After dividing the denominator and all coordinates by their common gcd, every nonzero result must belong to a listed orbit. The three cases give 1,376, 19 and 5,840 aligned pairs before testing these combinations. None survive.

This contradicts full support and proves the claimed integral row. To reproduce all finite checks, run `python3 thirteen.py` in this directory with Python 3.10 or later and assertions enabled. The code uses integer arithmetic and the standard library. This proof and the computation have had author checks only.
