# The binary image, the integral projections and a signed count inequality

Necessary conditions for [Conway 99](README.md), 12 December 2026. The graph is hypothetical throughout. Neither translated minimum $`178/9`$ nor $`196/9`$ is excluded. There is no symmetry assumption.

* Each weight-eight binary image word adds **at least three** vectors on average to the known negative projection shell of squared norm four, and **64** vectors to that of squared norm six. This uses actual graph lattice vectors before adjoining any glue.
* An inequality involving the signed induced counts through order eleven forces **330 short binary words** for one specified prism-free moment vector. At Seidel rank 36 the additional lattice constraints raise this to **336**. These thresholds are conditional on the moment vector, which need not be realized. The inequality itself is unconditional.
* The six-vertex test has a different outcome. Three integer vectors give simultaneous integral formal enumerators for the graph's Arf sign throughout the numerical prism range. This addresses the integral feasibility question for the projection in [YesterdaysLemon Wave 143](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave143-binary-s6-projection/README.md).

[Integer checker](binary_check.py) · [Prior work and scope](SOURCES.md)

## Two binary spaces

Over the binary field put $`C=\mathrm{im}(A)`$ and $`D_0=\ker A`$. Denote their weight counts by $`A_i,B_i`$. We have $`A^2=A`$ in this field, so they are nondegenerate orthogonal complements. Reduction of the characteristic polynomial gives dimensions 54 and 45, since 3 reduces to 1 and both 14 and $`-4`$ to zero. The image is even. Write $`r`$ for the Seidel rank at seven, with remaining values 36, 38, 40, 42.

We recall [Zhang's octad argument](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/binary-octad-zero-layer.md). For a binary support $`O`$ of size $`s`$ in either space, with $`e`$ induced edges and contact numbers $`d_i`$, all exterior contacts are even. The sum of $`\binom{d_i}{2}`$ over all vertices equals $`s(s-1)-e`$, and the exterior alone contributes at least $`7s-e`$. Thus $`s\ge 8`$ for nonzero words. Equality in $`C`$ forces a matching of four edges, with exterior contacts zero or two. Each pair has two exterior witnesses except that matched pairs have one. We call this a matching octad.

Also $`A_{92}=A_{94}=A_{96}=A_{98}=0`$. For the complement of such a word the exterior contacts are odd, so $`14s\ge99-s`$, leaving only $`s=7`$. After allocating one unit to each exterior vertex, there are six units left. The sum of contact squares is at most $`91+7^2`$ by convexity, whereas it is $`12s+2s^2-2e\ge176`$ since $`2e\le6`$.

## From a matching octad to the projection shells

Let $`U=3I-A+J/9`$, so $`U^2=7U`$. Use the original even lattice

```math
M=\{U z/\sqrt7:z\in\mathbb Z^{99},\ 3\mid\sum_i z_i\},
\qquad y_j=\#\{v\in M:v^2=2j\}.
```

Sign a matching octad by $`n`$, with entries $`\pm1`$ on it and zero elsewhere. Use only sums zero or $`\pm6`$. Then $`p=Un/2`$ gives $`p/\sqrt7\in M`$. Indeed $`z=4n-Un/2`$ has integral differences between coordinates since $`(3I-A)n`$ is even. Its constant fractional part is a multiple of a third. Subtract this fraction times the all-ones vector, preserving the coordinate sum modulo three, and apply $`U`$. The result is $`p`$.

On the octad the entries after removing the constant $`(\sum n_i)/18`$ are the signs on unsplit edges and twice the signs on split edges. Exterior entries after removing the constant are minus half the sum on the contact pair, or zero. Directly,

```math
(p/\sqrt7)^2=\tfrac14\left(24-2\sum_{ij\text{ matched}} n_i n_j+(\sum n_i)^2/9\right).
```

### Squared norm four

The six balanced signings with no split edges have $`p`$ equal to a signed unit vector with fourteen positive and fourteen negative sites. Write $`P,N`$ for these sign classes. The selected positive four-set $`E\subset P`$ is two isolated edges of the graph on $`P`$. Indeed a positive exterior entry requires two negative contacts. Likewise the negative four-set $`F\subset N`$ consists of two isolated edges in $`N`$. The $`P`$ sites see zero members of $`F`$ on $`E`$ and exactly two elsewhere. The analogous statement holds with signs reversed.

Suppose another representation uses $`E',F'`$. Counting edges from $`E`$ to $`F'`$ gives $`|E\cap E'|=|F\cap F'|`$. Each intersection has even size. If both have size two, subtract the two signed octads. This gives a nonzero neutral integral $`+3`$ label of squared norm eight, impossible by the minimum twelve in the [positive support lemma](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/rank-34-short-support/README.md). Thus distinct representations are disjoint.

Three representations would leave two unused sites of each sign. An unused positive site then sees six negative sites from the three representations, but at most one positive site, as every selected edge is isolated in $`P`$. This contradicts $`Ap=-4p`$. Multiplicity is at most two. The usual 462 signed triangle marks have nonintegral $`p`$, so

```math
y_2\ge462+3A_8.
```

### Squared norm six

There are 48 balanced signings splitting two edges. Their $`p`$ has four entries of magnitude two, precisely on the split edges. A repeated $`p`$ would agree there, and the other four signed positions in each representation agree in sign wherever they overlap. Subtracting again gives squared norm at most eight in the positive kernel. Thus all 48 marks per octad are distinct across the entire family.

There are also 16 signings with one minority site. Choose the sum six. In $`p-\mathbf1/3`$ the minority site is the unique $`-2`$, its mate the unique 2 and the other six sites the unique ones. All exterior entries are zero or $`-1`$. These signings are recovered uniquely, and reversing the sign changes the fractional part.

Compare with the lower-bound families of [Djematene C1 note 179](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/179_CODEX_RANG35_GRILLES_ET_JUMEAUX.md) and [note 186](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/186_CODEX_TRIANGLES_LOINTAINS_MULTIPLICITES.md), also counted in [Zhang's short support argument](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/rank-34-short-support/README.md).

* The integral $`p`$ there arise from nonedge differences, with entries of magnitude three, or from differences of disjoint anticomplete triangles, with all magnitudes at most one. An exterior point cannot see two sites of a triangle.
* For fractional part $`1/3`$ the path indicators give two entries 2 after removing the fraction. A negated six-set indicator with eight induced edges gives $`d_i-4`$ on its six sites after removing the fraction. To match our mark all six degrees would be at least two and at most one could be two. This requires degree sum at least 17, exceeding 16. Negation handles the other fraction.

Hence $`64A_8`$ can be added to the lower bound from those families. In particular, with no prisms, note 186 gives

```math
y_3\ge 73920+64A_8 .
```

The 73,920 consists of 8,316 nonedge differences, 16,632 signed paths, 41,580 signed six-set indicators and 7,392 ordered far-triangle differences. The cited collision proof applies because a grid contains prisms.

## Signed counts from the positive determinant

The Arf sign here is given in [Anton Kovaľ, Theorem 5.2](https://doi.org/10.5281/zenodo.23281436) and [Djematene C1 note 110, Section 3.6](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/110_ROUTES_CLOSES_ET_CODES_DES_DROITES.md). We give the link to the positive lattice for clarity. Let $`L`$ be the integral $`+3`$ eigenspace lattice. By primitivity $`L^*=Q\mathbb Z^{99}`$, with $`Q`$ as in the [positive projection calculation](README.md). Hence $`\sqrt7 L^*=B+\mathbb Za_i`$ has determinant $`7^{54-r}/11`$ by the index eleven, giving $`\det L=11\cdot7^r\equiv3\bmod8`$. Its reduction is $`C`$ by inclusion and dimension. In particular $`q(x)=\mathrm{wt}(x)/2\bmod2`$ on $`C`$ has Gauss sum $`-2^{27}`$. To see the sign, split the even form over the 2-adics into 27 planes with Gram diagonals $`2a,2b`$ and odd off-diagonal. Each plane has determinant $`4ab-1\bmod8`$ and binary Gauss sum $`2(-1)^{ab}`$. Thus an odd number of the planes have negative sign.

For a vertex set $`T`$ let $`e(T)`$ count its induced edges. Set

```math
S_t=\sum_{|T|=t}(-1)^{t+e(T)},\qquad
K_t(w)=[z^t](1+z)^{99-w}(1-z)^w.
```

For its characteristic vector $`v`$, polarization and $`A^2=A`$ over the binary field give $`q(Av)=t+e(T)\bmod2`$. For $`x\in C`$ one has $`(Av,x)=(v,x)`$ there. Translating the Gauss sum by $`Av`$, and also applying unweighted character orthogonality, gives the two transforms

```math
S_t=-2^{-27}\sum_{w\ {\rm even}}(-1)^{w/2}K_t(w)A_w,\qquad
B_t=2^{-54}\sum_{w\ {\rm even}}K_t(w)A_w .
```

### A dual inequality

Write $`D=11461338071040`$. With coefficients $`c_j`$ in increasing order from zero,

```math
\begin{aligned}
(c_0,\dots,c_5)&=(162608614,672053382,-31308422,-160973670,4908620,33416812),
\\ (c_6,\dots,c_{11})&=(-410412,-5837260,2235,761915,13253,-67035).
\end{aligned}
```

Put $`F=(\sum_{j=0}^{11} c_j S_j-6090110319591424)/D`$. Then

```math
\begin{aligned}
&A_8+.122A_{10}+.009A_{12}+.008A_{88}+.062A_{90}+.082B_8+.035B_{10}
\\ &\qquad\ge F+\frac{99c'_{15}+693c'_{24}+c'_{16}B_{16}
 +c'_{18}B_{18}+c'_{20}B_{20}}{D},
\end{aligned}
```

where $`c'_{15},c'_{24},c'_{16},c'_{18},c'_{20}`$ are respectively 37,869,518,848, 726,302,720, 45,466,550,272, 5,599,559,680 and 8,425,111,552. The decimals are exact.

Here is the finite proof. Let $`W`$ be the sum of $`A_i`$ for $`i=8,10,12,88,90`$ plus the sum of $`B_i`$ for $`8\le i\le12`$. These count the nonzero words of weight at most twelve in $`C+\langle\mathbf1\rangle`$ and $`D_0`$. The lists `CA` and `CB` in [the checker](binary_check.py) give an identity

```math
D W=\sum_i {\rm CA}_i A_i+\sum_i {\rm CB}_i B_i+\sum_j c_j S_j.
```

Substitute the transforms and check each of the 43 possible even weight coordinates, including zero. All coefficients on nonconstant counts on the right remaining after the minimum-weight exclusions are nonnegative. Move the terms indexed in $`W`$ to the left, round their resulting coefficients upwards as displayed, and use $`A_0=B_0=1`$. Also $`B_{15}\ge99`$ from closed neighborhoods and $`B_{24}\ge693`$ from their differences on edges. These differences are distinct by the image minimum.

### A test at one order-eleven vector

Use [these edge counts](edge_counts.txt), by order starting at zero, with the number of induced edges increasing from zero along each row. They are the projection of worker c9911's third vector with SHA-256 `5478ea60dba4742009c41cc2e61341ac79d510481acdb616f23909442e7be1ed` in the Davis order-eleven catalogue. Only the following twelve signed moments are needed.

```math
\begin{aligned}
(S_0,\ldots,S_5)&=(1,-99,3465,-56595,462924,-1821204),
\\ (S_6,\ldots,S_{11})&=(2734116,1553796,-5516824,-41769832,1531063456,-148271356944).
\end{aligned}
```

They give $`F=7686097813/23318152`$. The right side before the three variable kernel terms equals $`1479759493/4484260>329`$, so $`W\ge330`$.

At rank 36 use [Zhang's level-seven identity](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/rank36-four-types.md) and [exclusion of norm fourteen](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/rank36-no-fano.md). With $`N_t`$ the counts of integral neutral $`-4`$ labels of squared norm $`t`$, dropping nonnegative terms and using the prism-free bounds proved above gives

```math
\begin{aligned}
17150 N_{16}+4459 N_{18}+637 N_{20}
&\ge343(68 y_2+3 y_3)-36081542
\\ &\ge50757826+135828 A_8.
\end{aligned}
```

The labels have unit nonzero entries by the [short charge bounds](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/rank36-four-types.md). Reducing modulo two gives kernel words. Two signings of the same support agree up to sign, since their half-sum and half-difference have total squared norm at most 20 and each nonzero one would have squared norm at least fourteen. Hence $`B_t\ge N_t/2`$. With $`h=c'_{18}/(2\cdot4459 D)`$, the three variable terms in the inequality sum to at least $`h(50757826+135828 A_8)`$ by the least coefficient ratio. Moving that last term to the left, the largest remaining weight is $`1-135828h`$. Consequently

```math
W\ge\frac{1479759493/4484260+50757826h}{1-135828h}
=\frac{116393852149}{347169570}>335.
```

No assertion of existence or uniform short-word lower bound follows from this particular input. In particular, worker c9906 reports a separate twelve-term obstruction to the full gr0v vector. The [replay note](SOURCES.md#weight-ten-and-test-data) distinguishes that vector from the twelve signed moments used here.


## Where the six-vertex projection stops

Here the input is only $`S_0,\dots,S_6`$. In [Wave 143](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave143-binary-s6-projection/README.md) the variable $`n_3`$ equals three times 1386 minus three times the number $`P`$ of induced triangular prisms. The first six entries are as above and $`S_6=2734116-512P`$.

For every pair of integers $`0\le P\le1386`$ and $`0\le g\le66`$ the following gives nonnegative **integer formal counts** with $`A_{90}=g`$. Denote the three rows of [the witness](enumerator.txt) by $`u,v,w`$, indexed by the even weights in increasing order. Use

```math
(A_0,A_2,\ldots,A_{98})=u+Pv+gw .
```

The two transforms give integers on each generator separately. Their inverse MacWilliams equations, the signed identities through order six, and all the inequalities below can be checked at the four corners by affinity. The checker verifies nonnegativity, sizes, the constant terms, complement symmetry on the dual, $`|S_t|\le\binom{99}{t}`$, both Gauss sums, the [one-, two- and three-site lower bounds](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave131-binary-lcd-enumerator/derivation.md), and minimum weights 14 and 15. The formal rectangle deliberately covers values impossible for graphs, including values above [Zhang's grid bound of 64](https://github.com/mxym/math/blob/663a631e09854871db211dbb897790aa8e10d831/research/conway-99/grid-bound-64/README.md). No graph interpretation of every parameter pair is intended.

### Integral split counts

For each individual formal word of weight $`w`$, use two histograms for roots inside and outside the support. The index $`j`$ counts neighbors in the support. Write $`m`$ for inside membership, $`e`$ for the sum of $`j`$ on inside roots, and $`i=1`$ for an image word or $`i=0`$ for a kernel word. Require

```math
\begin{gathered}
0\le j\le14,\qquad 0\le w-j-m\le84,\qquad j\equiv im\bmod2,
\\ \sum j=14w,\qquad \sum j^2+e=12w+2w^2.
\end{gathered}
```

The sums use all 99 roots. These follow from the graph equations. There is also a congruence at two. For an image word with indicator $`x`$, $`Ux`$ is twice a 2-adic integral vector of coordinate sum zero. Thus $`7(x,Ux)=(Ux,Ux)`$ is divisible by eight. For kernel words apply the same argument to $`4I+A-2J/11`$. This gives

```math
e\equiv \begin{cases}3w+w^2&i=1,\\6w^2-4w&i=0\end{cases}\pmod 8 .
```

For all 110 occupied code and weight pairs, the checker finds histograms with at most three bins per side and verifies every displayed condition by integer arithmetic. It fixes the actual distinguished-row data for weights 14 in the image and 15 in the kernel, and their kernel complements, and uses the grid complement profile at image weight 90. To get all four [Wave 132 split tables](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave132-distinguished-biweight/derivation.md), multiply these histograms by the word multiplicities and use $`j`$ for open neighborhoods and $`j+m`$ for closed ones.

These are separate formal distributions. They do not enforce the involution that adds a particular neighborhood word across two different weights, split MacWilliams transforms, or a common realization by binary vectors. The order-eleven constraint illustrates one concrete limitation of the six-vertex data.

Run `python3 -I binary_check.py` in this directory. This verifies the certificate arithmetic, the individual signing profiles, the affine enumerators and the split distributions. The graph and lattice arguments are written proofs with the cited inputs. Independent review is pending. No Lean verification was performed.
