# A dimension obstruction to linear recovery in Erdős 1192

**Research partial, 12 December 2026.** [Issue #802](https://github.com/1337isnot1337/solved-conjectures/issues/802) · [Finite reduction](README.md) · [Checks](check_linear.py)

Erdős asks for an basis of order $r$ of the positive integers with $`\sum_{n\le x} f_r(n)^2=O_r(x)`$, where $f_r$ counts representations. See [the original question, p. 99, (10)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11) and [problem 1192](https://www.erdosproblems.com/1192). We use ordered tuples with repetition. The general question stays open.

A possible construction uses $r$ different sets, called colors, in a finite abelian group. It suffices that their **mixed** sum covers almost all targets with a power saving, provided the groups transfer to the integers and the union has energy of order the group size. See [the transfer lemma](VECTOR-TRANSFERS.md). One way to arrange coverage is to recover representatives by homogeneous linear equations. This works with two colors. We prove that from order three onwards, in the model below, at least one color has too few sums with **itself**.

The model allows different linear spaces, several projective parameters in a color, extension fields, repeated evaluation points and arbitrary auxiliary subalgebras. The proof needs no assumption about generic uniqueness or even finite fibers of the algebraic map.

## An almost-cover and the order-two comparison

Write the abelian group operation multiplicatively throughout this note. In $`G=(\mathbb F_q^\times)^3`$ take the sets parametrized by

```math
 (x,1,1),\qquad
 (1/y,1/y,1/(y-1)),\qquad
 (1,z,z-1)
```

where the coordinates are nonzero and defined. For a target $`(a,b,c)`$, solve $`z=by`$, $`z-1=c(y-1)`$ and $`x=ay`$. The mixed product has size $`(q-1)(1+(q-2)(q-3))`$. Indeed any distinct $b,c$ different from one work, and the only other case is $`b=c=1`$. Yet the order-three energy of the first color alone is $`(q-1)^5`$.

This example fits the model. Take a three-by-three array missing its upper right position. The group consists of nonzero entries modulo row and column scalings. Use rows $`(1,x)`$, $`(1,y,y-1)`$, $`(1,z,z-1)`$, each viewed as a projective line. Normalize the first column and second row to ones. Reading the other three positions in row order gives the displayed mixed product.

In order two let $`L=\mathbb F_{q^3}`$ and take the projectivization of $`U=\langle 1,\theta\rangle`$ for $`\theta\in L\setminus\mathbb F_q`$. Use its image and its inverse in $`L^\times/\mathbb F_q^\times`$. For every $`t\in L^\times`$, the planes $U$ and $tU$ intersect nontrivially. Each color has order-two energy $`2(q+1)^2-(q+1)`$. Equality of products gives proportional polynomials of degree at most two evaluated at $\theta$, hence the same unordered pair by factorization of homogeneous binary forms. The model uses two copies of $L$ and the diagonal subalgebra. [Ruzsa's theorem](https://doi.org/10.1007/BF01302934) already gives the integer result at order two.

## Model and theorem

Fix $`r\ge3`$. Work over $`F=\mathbb F_q`$ and bound the total algebra dimension by a constant $D$ independent of $q$. Implicit constants may depend on $D,r$. Each block $v$ belongs to one of the $r$ colors. Write $`v\in i`$ for blocks of color $i$.

* Let $`K_v/F`$ be a finite extension of degree $f_v$ and $A_v$ a finite-dimensional commutative unital $K_v$-algebra. Use a product of local factors $`L_p\oplus J_p`$, where $L_p$ is a finite extension of $K_v$ and $J_p$ is a nilpotent ideal. The decomposition is as vector spaces with $L_p$ a subfield in its factor. This includes $`L_p[t]/(t^m)`$. Each position $p$ belongs to just one block.
* Let $`W_v\subseteq A_v`$ be a $K_v$-linear space of dimension $`1+d_v`$, with $`d_v\ge1`$, meeting the units.
* Write $`A=\prod_v A_v`$, $`S=\prod_v K_v`$, and choose any unital $F$-subalgebra $`C\subseteq A`$. Put

```math
 G=A^\times/(S^\times C^\times),\qquad
 N=\dim_F A-\dim_F S-\dim_F C+\dim_F(S\cap C).
```

Let $P_v$ be the image in $G$ of the units in $W_v$ with ones in the other blocks. Put

```math
 B_i=\prod_{v\in i}P_v,\qquad B=\bigcup_i B_i,\qquad
 D_i=\sum_{v\in i} f_v d_v,\qquad d=\sum_i D_i .
```

Write $`X^{(r)}`$ for the set of products of $r$ elements of $X$. The energy $E_r(X)$ counts ordered pairs of $r$-tuples from $X$ having the same product.

We have $`|G|\asymp q^N`$ and $`|B_i|\ll q^{D_i}`$. Indeed field scalars identify proportional parameters. For any unital subalgebra the multiplication determinant is nonzero at one and has bounded degree. Thus the proportion of units is bounded below for large $q$ by the elementary polynomial zero bound. The units of a subalgebra are exactly its elements invertible in the larger algebra, by injectivity of multiplication on the subalgebra. This proves the order formula.

For $`y\in A^\times`$, membership of its class in the mixed product is equivalent to finding a unit $`c\in C`$ with

```math
 yc\in\prod_v W_v .
```

The scalar factors preserve the spaces. Thus one can solve a homogeneous system on $C$ and test for a unit in its kernel. The number of unknowns minus the number of equations is $`d-N+\dim_F(S\cap C)`$. At $`d=N`$ this equals the dimension already forced by scalar ambiguity at any successful solution.

**Theorem.** Suppose $`N>0`$. If $`d\le N`$, then

```math
 \min_i |B_i^{(r)}|\ll q^{N-1}.                                     \tag{1}
```

Consequently, at $`d=N`$, if a fixed positive fraction of the group is in $`B_1\cdots B_r`$, then

```math
 E_r(B)\gg q^{N+1}.                                                 \tag{2}
```

More generally, if $`|B_i^{(r)}|\gg q^N`$ for every color along a sequence with $q$ tending to infinity, then for all sufficiently large $q$, with $`k=\sum_v f_v`$,

```math
 d-N\ \ge\ \left\lceil\frac{(r-3)k+2}{r-2}\right\rceil
 \ \ge\ r-1 .                                                       \tag{3}
```

The bound $`r-1`$ is sharp without further restrictions on $N$. Put one two-coordinate block in each color, take all of $`F^2`$ as its space, and require in $C$ that the second coordinate of block $i$ equal the first of block $`i+1`$ cyclically, independently for each $i$. The product of the second-to-first ratios identifies $G$ with $`F^\times`$. Indeed the ratios may be changed by arbitrary factors of product one. Each color gives the full group, with $`N=1`$ and $`d=r`$.

To see (2), mixed coverage forces $`|B_i|\gg q^{D_i}`$ for every $i$ by multiplying the individual upper bounds. If the $D_i$ are unequal, some $`r D_i>N`$, so Cauchy–Schwarz gives $`E_r(B)\ge |B_i|^{2r}/|G|\gg q^{N+2}`$. Otherwise use (1) and $`E_r(B)\ge |B_i|^{2r}/|B_i^{(r)}|`$. This also proves (2) if mixed coverage is replaced by the individual size lower bounds.

## Proof of the dimension bound

We give uniform necessary inequalities for large self-products. Every failure of one of these inequalities gives (1). The inequalities together imply (3), proving (1) also in the case $`d\le N`$.

### What remains after omitting a color

Write $`J=\prod_p J_p`$, $`g_p=[L_p:F]`$. The reduction of $C$ in $`\prod_p L_p`$ is a product of fields $E_e$ embedded diagonally, with possibly different embeddings, on a partition of the positions $p$ into classes $e$. Indeed the projection onto each $L_p$ has field image. Group equal kernels and use the Chinese remainder theorem for distinct maximal ideals. The reduced part belongs to $C$ itself. Raising to a common large power of $q$ that fixes every $L_p$ kills all nilpotent parts. Thus $`C=(\prod_e E_e)\oplus U`$ with $`U=C\cap J`$ closed under multiplication. The coordinate idempotents of the classes preserve $U$.

The unit group splits into the residue units and $`1+J`$. The same splitting holds for $C$, and $S$ consists of residue scalars. For each $i$, project away the blocks of color $i$. The index of the projected $`S^\times C^\times`$ in the remaining units equals the index in $G$ of the image of all units supported in color $i$. If this is $`\gg q`$, (1) follows since that image contains $`B_i^{(r)}`$.

In particular $U$ must project **onto the entire nilpotent space of the remaining colors**, since a missing dimension gives index at least $q$. This has two consequences.

1. For a position $p$ of color $i$ and $`x,y\in J_p`$, lift the vector supported at $p$ with entry $x$ to $U$ allowing errors in just one other color. Lift $y$ allowing errors in a third color. Their product is supported only at $p$ and equals $xy$ there. Hence $`\prod_p J_p^2\subseteq U`$. This uses $`r\ge3`$.
2. If a class $e$ omits some color, projection away from that color and multiplication by the idempotent of $e$ show that $U$ contains the entire nilpotent space of $e$.

Modulo $`1+\prod_p J_p^2`$, multiplication of the unipotent coordinates is addition. Only classes meeting every color can contribute any of these additive coordinates to $G$.

### Counting the residue scalars

Put $`b_e=[E_e:F]`$. Write $h_{ei}$ for the sum of $`g_p/b_e`$ over positions in $e$ of color $i$. These are nonnegative integers. Put $`h_e=\sum_i h_{ei}`$. A class with $`h_e=1`$ has one position with its full field of scalars already in $C$. It contributes nothing to $G$.

Call a position active if $`h_e\ge2`$ for its class, and call a block active if it has an active position. Write $k'$ for the sum of $f_v$ over active blocks. Each color needs an active block, since otherwise its whole image is trivial. For each $i$, count residue scalars on active positions after omitting that color. The available block scalars have dimension $`\sum_{v\ {\rm active},\,v\notin i}f_v`$. Each visible active class supplies $b_e$ more dimensions. At least one dimension is lost since multiplying all block scalars by the same element of $`F^\times`$ and dividing all class scalars by it has no effect. Comparison with the remaining residue fields gives the necessary inequality

```math
 \sum_e b_e\max(0,h_e-h_{ei}-1)
 \ \le\ \sum_{v\ {\rm active},\,v\notin i}f_v-1 .                  \tag{4}
```

Indeed the ignored singleton classes contribute zero to the left. A deficit of one dimension makes the index on these residue coordinates $`\gg q`$, which gives (1).

Let $m_v$ be the sum of $`g_p/f_v`$ over active positions in block $v$. Let $a_v$ count the same weights just for classes meeting all colors. Summing (4) over omitted colors gives

```math
 (r-2)\sum_v f_v(m_v+a_v)\ \le\ 2((r-1)k'-r).                       \tag{5}
```

To see this, the total contribution of a class on the left of the sum of (4), divided by $b_e$, is

```math
 \sum_i\max(0,h_e-h_{ei}-1)
    =(r-1)h_e-r+\mathbf 1_{\{\text{only one color in }e\}}.
```

For $`h_e\ge2`$ this is at least $`(r-2)h_e/2`$. For a class meeting all colors we have $`h_e\ge r`$, and the contribution is at least $`(r-2)h_e`$. This gives both weights in (5).

### The number of products within a block

For an active block we have two bounds,

```math
 |P_v^{(r)}|\ll q^{\,f_v\min(r d_v,\ m_v-1+a_v d_v)} .               \tag{6}
```

The first exponent counts parameters. For the second, the products of active residue coordinates have at most $`O(q^{f_v(m_v-1)})`$ possibilities after quotienting by $`K_v^\times`$. This scalar acts freely on any nonempty list of nonzero residues.

At a position $p$ in a class meeting all colors, write a unit from $W_v$ as $`\ell+n`$, with $`0\ne\ell\in L_p`$ and $`n\in J_p`$. Its unipotent coordinate modulo the square of the radical is $`n/\ell\bmod J_p^2`$. All such coordinates lie in an affine $L_p$-space of dimension at most $d_v$. Indeed the pairs $`(\ell,n\bmod J_p^2)`$ belong to the $L_p$-span of the images of a $K_v$-basis of $W_v$, of size $`d_v+1`$. Divide by $\ell$ and intersect the span with the hyperplane of first coordinate one. Adding $r$ such coordinates stays in a translate of the same direction space, so gives at most $`q^{g_p d_v}`$ possibilities. Multiplying these bounds proves (6), including in characteristics dividing $r$.

Put $`\delta_v=\max(0,r d_v-m_v+1-a_v d_v)`$ for active blocks. Then

```math
 \delta_v\ge r+1-m_v-a_v .
```

Indeed if $`a_v\le r`$ use $`d_v\ge1`$, and otherwise the right side is negative. For inactive blocks set $`\delta_v=r d_v`$, since their product set is trivial. Now (5) gives

```math
 \begin{aligned}
 \sum_v f_v\delta_v
 &\ge (r+1)k'-\frac{2((r-1)k'-r)}{r-2}+r(k-k')
 \\ &\ge \frac{r((r-3)k+2)}{r-2}.
 \end{aligned}                                                     \tag{7}
```

As $`B_i^{(r)}=\prod_{v\in i}P_v^{(r)}`$, the necessary inequality for color $i$ from (6) is

```math
 N\ \le\ rD_i-\sum_{v\in i} f_v\delta_v.
```

The exponents are integers, so any failure proves (1). Otherwise sum over the $r$ colors and apply (7) to obtain (3), using $`k\ge r`$. This completes the proof.

## Checks and limits

Run `python3 -I -O -B check_linear.py` in this directory. The [checker](check_linear.py) counts the three-color example for nine primes and verifies the projective two-color coverage and energy for five primes. It enumerates all 2,825 subspaces in three copies of $`(t)\subset\mathbb F_2[t]/(t^3)`$. Exactly 64 project onto every pair, two of them are also closed under multiplication, and both contain all three squares. It also checks 488,244 weighted class counts in (5). These checks illustrate the written argument. No Lean verification.

The [signed translates obstruction](SIGNED.md) studies coverage by many copies of a single projective line. The [mixed curve](MIXED-CURVES.md) and [single mixed sum](ONE-MIX.md) results study missed targets for polynomial parametrizations. Here even a successful mixed cover fails at the energy step. The argument uses the algebra of the hidden multipliers and the independent projective scalings. It does not rule out arbitrary rational maps, more parameters with large fibers, overlapping nonlinear constraints, or unbounded-dimensional families.

For context, the [December weak-tail construction](https://github.com/conjectures-io/conjectures-contribution/pull/183) gives a double-logarithmic loss at the second moment. The [projection bounds](ADAPTIVE.md) treat a different class of lifts. Neither supplies a linear estimate in the outstanding orders. The result here is a restriction on one approach to the [original question](https://www.erdosproblems.com/1192), with no claim of a resolution or of exclusive priority.
