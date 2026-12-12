# Odd discriminant classes inside the rooted 40-space

Research note for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 2026-12-12.
This is a necessary condition. The graph's existence remains unresolved here.
The argument uses neither an automorphism nor a choice between the squared minima $178/9$ and $196/9$ on the other eigenspace.

## Statement

Fix any vertex of a hypothetical $`\mathrm{srg}(99,14,1,2)`$.
Use [the rooted decomposition](../README.md), with $N$ the unsigned $14$ by $84$ matrix of nonmate pairs of neighbors, $M$ the mate involution, $B$ the outer adjacency, and $`K=\ker N\cap\mathbb Z^{84}`$.
Let $T$ be the integral $+3$ summand of $K$. Write $`K^*`$ for the dual in its own span with the ordinary dot product.

**Bound.** If $`0\ne y\in T_{\mathbb Q}\cap K^*`$ and $`m=15(y\cdot y)/14`$ is integral, then $`m\ge6`$.
Equality requires one of two explicitly described signed configurations below.
In particular every maximal isotropic extension $F$ at seven of $`(4I+B)K`$, in the metric $`\langle x,y\rangle=x\cdot y/7`$, satisfies

```math
\min_{0\ne y\in F^*} 15\langle y,y\rangle\ \ge\ 12.
```

The result concerns the embedding in the specific pair coordinates. The abstract local discriminant calculation is due to [Dilan Djematene, note 80, L17](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/80_ETINCELLE_ARITHMETIQUE.md).
We use the positive charge labels of [Yongxian Zhang, complementary rank 56, sections 1 and 2](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/complementary-rank56/README.md).

## Why this is a dual minimum

Write $P$ for the orthogonal projector onto $`T_{\mathbb Q}`$.
On $K$ one has $`4I+B=7P`$.
By L17, $T$ is even, unimodular at two, and has elementary discriminant groups at $3,5,7$ of dimensions $8,6,k$ respectively.
In particular $`\det T=3^8 5^6 7^k`$, and the $7$-form is split.
For clarity, split here means a totally isotropic subspace of half the dimension.
The $7$-primary discriminant has determinant character $`(-1)^{k/2}`$ over $`\mathbb F_7`$, as required since $-1$ is nonsquare.

Put $`W=7PK`$ with the divided metric.
This is even integral since for $`x\in K`$ one has $`\langle 7Px,7Px\rangle=x\cdot(4I+B)x`$ and $B$ is symmetric with zero diagonal.
At seven, $K$ is unimodular and $T$ is primitive, so $`PK=T^*`$ locally in the ordinary metric. Indeed every linear functional on a primitive summand extends to the free ambient module.
Thus a local Gram matrix for $W$ at seven is $`7G_T^{-1}`$ for an ordinary local Gram matrix $G_T$ of $T$.
In a decomposition $`G_T=U\perp7V`$ with both blocks unimodular, $V$ has rank $k$ and determinant character $`(-1)^{k/2}`$.
Since $`3^8 5^6`$ is a square, $U$ has the same character. The discriminant of $W$ therefore has dimension $40-k$ and character $`(-1)^{(40-k)/2}`$, also split.
At all other primes $W=T$ locally as modules, with the form divided by the unit seven.
It follows that $F$ is even, of determinant $`3^8 5^6`$ and discriminant exponent $15$.

For $`y\in F^*`$ one has $`y\cdot x=\langle y,7Px\rangle\in\mathbb Z`$ for every $`x\in K`$.
Moreover $`15\langle y,y\rangle`$ is integral by the exponent, and even since $`15y\in F`$ and $15$ is odd. This proves the application of the stated bound to the dual.

## The odd residue and the star inequality

Now let $y$ satisfy the hypotheses of the bound.
The exponent of the discriminant of $K$ at odd primes divides $15$.
This follows also from the primitive orthogonal complement of $K$ in $`\mathbb Z^{84}`$, generated at odd primes by the rows of $N$.
Indeed, if all sums $`a_i+a_j`$ on nonmate pairs are integral at an odd prime then a triangle of nonmate pairs gives $`2a_i`$ integral for each $i$.
The Gram matrix of those rows is $`G=NN^\mathsf T=11I+J-M`$.
In mate-antisymmetric coordinates it is $12I$, and in mate-symmetric coordinates it is $`10I+2J_7`$, whose inverse is $`I/10-J_7/120`$.
The complement and $K$ have isomorphic discriminant groups by primitivity in a unimodular lattice, or by extending integral linear functionals and projecting.
At two $y$ pairs integrally with $T$ and $T$ is unimodular there.
Hence $`z=15y`$ is integral.

Modulo $15$, $z$ annihilates $K$. The matrix $N$ is surjective modulo $3$ and $5$ by the same triangle argument. Since the integral kernel is primitive of rank $70$, its reduction is the full kernel at both primes.
Consequently $`z\equiv N^\mathsf T a\pmod {15}`$ for a unique $a$ modulo $15$, with $`Ga\equiv0`$.
Splitting into the two mate spaces gives precisely

```math
a_{i,\pm}=5s\pm5t_i+3b_i\pmod {15},\qquad
s,t_i\in\mathbb F_3,\quad b_i\in\mathbb F_5,\quad \sum_i b_i=0.
```

Take representatives in $`\{0,\ldots,14\}`$, put $`w=N^\mathsf T a`$, and write $`z=w+15n`$.
Since $`Nz=0`$, we have $`2\sum_e z_e=0`$, hence $`\sum n_e=-12\sum a_i/15`$ is a multiple of four.
Expanding $`(z-w)^2`$ using $`z\cdot w=0`$ yields

```math
210m+\lVert w\rVert^2=225\lVert n\rVert^2\equiv0\pmod {450}.
```

For each anchor $i$ take the twelve residues on its star in the interval $0$ through $14$.
Their sum is $15u$. Subtract $15$ from the $u$ largest entries and call the sum of the resulting squares $`L_i`$.
This minimizes the squared norm for that star subject to sum zero.
Indeed if two entries of a minimizing lift differ by more than $15$, shifting $15$ between them improves the cost. Thus all entries lie within $15$ of zero, and a nonzero entry of magnitude $15$ is impossible as it would require an opposite sign. Among the remaining choices one minimizes by subtracting from the largest residues.
Counting every edge twice gives $`\sum_i L_i\le420m`$.

The [finite checker](check.py) runs with `python3 check.py` in this directory and uses only integers.
Swap mates to put each $t_i$ in $`\{0,1\}`$ and sort the seven pairs $`(b_i,t_i)`$.
Global negation reduces $s$ to $0$ or $1$. For $s=0$ keep the lexicographically lesser of the two sorted lists related by negating the $b_i$.
Letters a through e represent $b_i$ equal to $0$ through $4$, with capitals for $t_i=1$.
There are $3488$ representatives with total orbit size $102515625$.
For $`1\le m\le6`$ the congruence and inequality leave exactly these rows.

| Pattern | $m$ | $`\sum_i L_i`$ | $g$ | Numerator $c$ in anchor order |
| --- | --- | --- | --- | --- |
| `1abbbbDD` | 4 | 1680 | 5 | `20 20 -13 -13 -13 -13 -13 -13 -13 -13 31 -24 31 -24` |
| `1aabbbbb` | 5 | 1200 | 5 | `20 20 20 20 -13 -13 -13 -13 -13 -13 -13 -13 -13 -13` |
| `0ABccddE` | 6 | 2340 | 5 | `20 -35 -13 -68 9 9 9 9 -24 -24 -24 -24 53 -2` |
| `1Addddee` | 6 | 2040 | 0 | `55 0 11 11 11 11 11 11 11 11 -22 -22 -22 -22` |

## Lifting out of the 84 coordinates

For the stated row put $`\alpha=c/165`$ and $`\sigma=\sum_i\alpha_i`$.
In the order root, anchors, outer vertices, form

```math
u=\left(-3\sigma,\ (4I+M-J)\alpha,\ y+N^\mathsf T\alpha\right).
```

The rooted identities $`BN^\mathsf T=N^\mathsf T(J-I-M)`$, $`Ny=0`$, $`By=3y`$ and the formula for $G$ give $`Au=3u`$.
Choose $q=1$ when $g=5$ and $q=0$ otherwise.
Then $`b=u+(q/11)\mathbf1`$ is integral. For the outer coordinates this follows from $`c_i\equiv-11a_i+15g\pmod {165}`$ and $`2g+q\equiv0\pmod {11}`$.
The root and anchor coordinates are direct substitutions, also checked by the script.
Orthogonality gives

```math
Ab=3b+q\mathbf1,\qquad \sum b_i=9q,\qquad
\lVert b\rVert^2=\frac{14m}{15}+7\alpha^\mathsf T(4I+M+2J)\alpha+\frac{9q^2}{11}.
```

The first two rows both give $q=1$ and squared norm $11$.
As in Zhang's charge-one exclusion, $`\sum b_i(b_i-1)=2`$ leaves one exceptional entry, either $-1$ or $2$, and all other entries zero or one.
A lone $-1$ cannot have neighbor sum $-2$.
A lone $2$ cannot have any zero neighbor, since such a neighbor must have neighbor sum one. There are only seven entries equal to one. This proves the bound.

## Equality

Number the anchors from $0$ to $13$, with consecutive mate pairs.
Write $d$ for the anchor entries of $b$ and $B_0$ for its root entry.
The outer entries $x$ have star sums $`Nx=3d+(q-B_0)\mathbf1-Md`$.
For each equality row the inequality

```math
\sum_i\lvert(Nx)_i\rvert\le2\sum_e\lvert x_e\rvert\le2\lVert x\rVert^2
```

is an equality by substitution.
Hence all outer entries are $0,1,-1$ and each nonzero outer entry joins two star indices of its own sign.

* For `1Addddee`, $q=0$ and the squared norm is $14$. The root is $-1$, anchor $0$ is $1$ and anchors $10$ through $13$ are $-1$. The rest of the anchors are zero. The outer cost is $8$ and the star sums are `4 0 1 1 1 1 1 1 1 1 -1 -1 -1 -1`. This gives seven sites of each sign, with the root on a crossing edge. The unique-edge and seven-site structure is [Zhang's norm-14 classification](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/plus14-old-shell-bridges.md).
* For `0ABccddE`, $q=1$ and the squared norm is $25$. The root and anchor $12$ are both $2$. The anchor list is `1 0 0 -1 1 1 1 1 0 0 0 0 2 1`. The outer cost is $10$ and the star sums are `2 -2 0 -4 1 1 1 1 -1 -1 -1 -1 4 0`. Each sign therefore occupies five outer pairs giving degrees $4,2,1,1,1,1$ on its own six anchors. The two high anchors must be joined, since otherwise six required incidences would have only four available ends. One low anchor meets the degree-two anchor and the other three meet the degree-four anchor. There are four choices on each side before imposing the unknown edges of $B$.

These are necessary configurations. The finite computation only enumerates residue data and checks the four displayed lifts. It neither constructs an adjacency matrix nor excludes all extensions.
