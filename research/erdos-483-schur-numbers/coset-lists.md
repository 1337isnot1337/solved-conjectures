# A logarithmic bound for lists of cosets in binary Schur colourings

**Partial result, 12 December 2026.** [Issue 1210](https://github.com/1337isnot1337/solved-conjectures/issues/1210#issuecomment-7649717428) · [Group transfer](finite-abelian-transfer.md) · [Finite check](check_coset_lists.py)

An unbounded ratio of dimension to colour count in sum-free colourings of binary vector spaces would disprove the exponential bound in [Erdős 483](https://www.erdosproblems.com/483). [Plasma AI, Proposition 8 and condition (A)](https://erdosproblems.ai/wiki/research/schur_number_growth/invariant_palette_rule) bound the dimension when each new colour layer fits in a single coset whose direction avoids the earlier class. Here we permit lists of cosets, with a logarithmic cost, and can leave some colours entirely unrestricted. The affine span of a list may have a direction in the older class. The last section gives a sharp example where this happens.

## Theorem

Let $`V=\mathbb F_2^d`$ have a full flag $`0=V_0\lt V_1\lt\cdots\lt V_d=V`$ with $`\dim V_j=j`$. Let $`A_1,\ldots,A_k`$ be subsets of $`V\setminus\{0\}`$. For colour $i$ fix a positive integer $`L_i`$. For each $`j\ge1`$ require a subspace $`K_{ij}\le V_{j-1}`$ with

```math
K_{ij}\cap A_i=\varnothing,\qquad
A_i\cap (V_j\setminus V_{j-1})
\text{ contained in at most } L_i\text{ cosets of }K_{ij}.
\tag{1}
```

The direction may change with both indices. Only containment is required. Put

```math
r_i=1+\lfloor\log_2 L_i\rfloor,\qquad R=\sum_i r_i .
```

There exists a subspace $`U\le V`$ disjoint from every $`A_i`$ such that

```math
d\le R+(R+1)\dim U .
\tag{2}
```

In particular, if these sets cover every nonzero point then $`d\le R`$. No sum-free assumption is needed for (2). In its application, a whole coset inside a sum-free class has a direction avoiding that class, since the direction consists of sums of pairs in the coset.

Suppose instead a sum-free colouring has these $k$ controlled classes and $b$ further classes with no condition (1). Then

```math
d\le R+(R+1)\log_2\left(b!\sum_{j=0}^b\frac1{j!}\right).
\tag{3}
```

For bounded $b$ and bounded list sizes, this still gives a constant upper bound on the dimension gained per colour. For instance, a construction with $`d\ge c k\log_2 k`$ and no extra colours must have geometric mean list size at least $`k^c/2`$, for every choice of flag and certificates. No bound on the list sizes has been established for unrestricted colourings.

## Proof

Here is the linear-algebra fact we use. For subspaces $`E_i`$ of one vector space and positive integers $`r_i`$, we can take $`r_i`$ vectors from each $`E_i`$, all independent together, provided

```math
\dim\sum_{i\in I} E_i\ge \sum_{i\in I}r_i
\qquad\text{for every subset }I .
\tag{4}
```

This is [Rado’s independent transversal theorem](https://doi.org/10.1093/qmath/os-13.1.83) with repeated sets. For a direct proof, repeat subspace $`E_i`$ exactly $`r_i`$ times. Each subfamily has span of dimension at least its size by (4). Induct on the number of entries. If a nonempty proper subfamily attains equality, choose independent representatives in it by induction. Quotient by its span and use induction on the other entries. The hypothesis there follows by adjoining the tight subfamily before quotienting. Lift the representatives back. If there is no tight proper nonempty subfamily, choose any nonzero representative of the first entry and quotient by its line. Every remaining nonempty subfamily had at least one dimension of slack. The empty family needs no choices.

We prove (2) by induction on $d$, with $`d=0`$ immediate. Under restriction to a subspace $`W\le V`$, intersect the flag with $W$ and discard repetitions. Each jump is still by one dimension. A surviving layer is a subset of the corresponding original layer, and each listed coset cuts $W$ in an empty set or a coset of $`K_{ij}\cap W`$. Thus the hypotheses are hereditary.

Write $`H=V_{d-1}`$ and choose $`a\in V\setminus H`$. Only consider the colours occurring on $`a+H`$. For each, take $`E_i=K_{id}^{\perp}\le H^*`$, the annihilator of the top direction in the dual of $H$.

**If (4) fails**, choose a violating $I$, write $`s=\sum_{i\in I} r_i`$, and restrict to

```math
W=\bigcap_{i\in I}K_{id}\le H .
```

The codimension in $V$ is $`1+\dim\sum_{i\in I}E_i\le s`$. All colours in $I$ disappear on $W$ by (1). Induction with budget $`R-s`$ gives a subspace $`U\le W`$ avoiding all the classes with

```math
d\le s+\dim W\le R+(R-s+1)\dim U .
```

**If (4) holds**, make all the independent choices. Each group of $`r_i`$ forms, applied to $`h\in H`$, is constant on each of the at most $`L_i`$ cosets covering the top class after translation by $a$. Since $`2^{r_i}>L_i`$, some binary pattern is absent. Prescribe an absent pattern for each group. Independence makes the joint evaluation map onto, so the simultaneous solutions form a nonempty coset $`h_0+W`$ with $`W\le H`$ and $`\dim W\ge d-1-R`$. By construction $`a+h_0+W`$ avoids all the controlled colours.

Induction gives a subspace $`U_0\le W`$ with $`\dim W\le R+(R+1)\dim U_0`$ missing those colours. Adjoin $`a+h_0`$ to a basis of $`U_0`$. The new points are all in the safe coset, since the field is binary. The resulting $U$ has dimension $`\dim U_0+1`$, so

```math
d\le 1+R+\dim W\le R+(R+1)\dim U .
```

This proves (2). For (3), colour the edges on $U$ by the colour of the sum of their endpoints. A monochromatic triangle gives a monochromatic Schur triple, and only the $b$ extra colours occur. The maximum number $`M_b`$ of vertices in such an edge colouring satisfies $`M_0=1`$ and $`M_b\le1+bM_{b-1}`$ by splitting the neighbours of one vertex according to edge colour. Thus $`|U|\le b!\sum_{j=0}^b1/j!`$, giving (3).

## A case beyond one coset

Use the [earlier three-colour example](check_group_transfer.py) in the additive group of $`\mathbb F_{16}`$, with classes the multiplicative cosets of the fifth roots of unity. The five roots sum to zero, and every four are independent over $`\mathbb F_2`$. Indeed a primitive fifth root has degree four since 2 has order four modulo 5, so the only nontrivial binary relation on the five powers is their total sum. Multiplication by a nonzero scalar preserves these properties. In particular the three classes are sum-free.

Take **any** full flag. In the top affine half each class has positive even size by spanning and the zero sum. The sizes are therefore 4, 2 and 2. For the four points $`x_1,\ldots,x_4`$ of one colour the remaining point $`x_1+x_2+x_3+x_4`$ is in the older half. It belongs to the direction of the affine span of the four. A one-coset certificate is impossible. But the plane spanned by $`x_1+x_2`$ and $`x_1+x_3`$ avoids the class because its nonzero points are pair sums. Two cosets of this plane suffice.

Every other colour layer has size at most three. For the lower layers this follows because four independent vectors cannot lie in a space of dimension at most three. For any set of one to three points, every nonzero vector in the direction of the affine span is a pair sum. A single coset thus suffices for each of these layers. The exact list sizes are 2, 1 and 1, so $`R=4=d`$. Independent copies, with a separate palette per copy and the colour read in the last nonzero copy, give equality in every dimension divisible by four with the concatenated flags. Earlier whole copies are included in the directions of the certificates for a new copy.

## Checks and scope

The [checker](check_coset_lists.py) reuses the existing cubic-coset colouring. On homelab, `python3 -I -B check_coset_lists.py` enumerated the 67 subspaces and 315 full flags, minimised the list sizes over all permissible directions and checked (2) for all 2,520 choices of a flag and a subset of the controlled colours. The proof of the general bound is independent of these computations.

The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/1210#issuecomment-7649717428) covers the original problem. The single-coset bound and the earlier [obstruction for arbitrary palette blocks](arbitrary-palette-blocks.md) have different hypotheses. The present result permits several cosets per layer and supplies a subspace for the unrestricted colours even when the listed ones do not cover. It gives no unrestricted exponential bound. Written argument with author checks only. No independent review or Lean verification.
