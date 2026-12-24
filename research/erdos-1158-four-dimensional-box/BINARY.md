# A counting proof of the binary rank obstruction

[Issue #1472](https://github.com/1337isnot1337/solved-conjectures/issues/1472) · [Paired theorem](paired.md) · [Lean source](BinaryBoxes.lean)

**Scope.** Over the field of order two take $`d\ge6`$ and four label sets of size $`2^d`$. A vertex in each part consists of a label and one field coordinate. A scalar lift is given by a four-label table plus the sum of the four field coordinates, with edges at value zero. A box uses two distinct vertices from each part and all sixteen quadruples.

For every box-free scalar lift, split the four labels into pairs in any of the three ways. Regard the table as a matrix $`M(p,z)`$ across that split. For every pair of basepoints the following centered matrix has rank at least $`d+1`$ over the field.

```math
M(p,z)-M(p,z_0)-M(p_0,z)+M(p_0,z_0).
```

This is the binary case of the existing written theorem. The [previous Lean coverage](https://github.com/1337isnot1337/solved-conjectures/blob/e7623cef6c2ce324007221c367b67f6ec15c78ed/results/erdos-1158-affine-boxes/FORMALIZATION.md#L88-L93) left even fields in dimensions six and seven open. Here `rank_binary` adds those two dimensions for the field of order two. Larger even fields in those dimensions and the unrestricted exponent in [Erdős 1158](https://www.erdosproblems.com/1158) are outside this result.

## The Latin-square step

Suppose a Latin square $`A`$ has an offset $`E`$ in the binary field. Whenever distinct rows and columns satisfy $`A(i,x)=A(j,y)`$, suppose also

```math
A(i,y)=A(j,x),\qquad E(i,x)-E(i,y)-E(j,x)+E(j,y)=1.
```

**Claim.** The order is at most eight.

Choose a reference row $`o`$. Define $`T_i`$ by $`A(o,T_i x)=A(i,x)`$ and put $`f_i(x)=E(i,x)-E(o,x)`$. For a fixed column $`x`$ the map $`i\mapsto T_i x`$ is bijective. We have $`T_o=1`$ as a permutation. The opposite-diagonal rule for rows $`i,o`$ gives $`A(i,T_i x)=A(o,x)`$, so each $`T_i`$ is an involution. For rows $`i,j`$ the columns $`T_i x,T_j x`$ now have equal diagonal symbols. The other diagonal gives $`T_iT_j=T_jT_i`$.

Write $`\Delta_j f(x)=f(T_jx)-f(x)`$. Adding the offset equations on rows $`i,o`$ and $`j,o`$ to that for rows $`i,j`$ on the indicated translated columns gives, for distinct nonreference rows,

```math
\Delta_j f_i(x)-\Delta_i f_j(x)=1.
```

If the order exceeds eight, fix two distinct nonreference rows $`i,j`$. Choose $`r`$ so $`T_r x_0=T_j T_i x_0`$ at one column. Commutation and bijectivity at $`x_0`$ give $`T_r=T_j T_i`$ everywhere, with $`r\ne o`$. Set

```math
Z(x)=f_i(x)+f_j(T_i x)-f_r(x).
```

For any $`s`$ outside $`\{o,i,j,r\}`$, use the difference equation for $`(i,s)`$ at $`x`$, for $`(j,s)`$ at $`T_i x`$ and subtract the one for $`(r,s)`$ at $`x`$. The three differences of $`f_s`$ telescope. Hence $`Z(T_s x)-Z(x)=1`$. For any fixed $`x`$, at most four translations can stay in its level set. There are only two levels and the translations from $`x`$ cover all columns. This proves the claim.

**Sharpness of the claim.** On three-bit words take $`A(i,x)=i\mathbin{\oplus}x`$ and the binary dot product of $`x`$ with the mask indexed by $`i`$ in the list $`(0,1,3,6,7,4,5,2)`$, starting at index zero. The theorem `binary_latin_attained` checks the witness in the kernel. It attains the abstract Latin bound only.

## Transfer to the lift

The [paired construction](paired.md) uses a table of the form $`\langle A(p),B(z)\rangle+E(p)+F(z)`$ in dimension $`d`$. Assuming it is box-free, `latin_squares` gives a Latin array on each side. Equal diagonal coefficients leave at most two independent differences, so `card_common_kernel_two` supplies the size condition for `plane_condition`. This forces the opposite diagonal equality in characteristic two and a nonzero offset difference, necessarily one. The claim contradicts $`2^d>8`$. This is `paired_hasBox_binary`. A centered matrix of rank at most $`d`$ would give such a paired table after restoring the row and column offsets. The existing `rank_ge_all_splits_of_paired` carries this out for all three splits.

## Credit and reproduction

The [collection](https://github.com/1337isnot1337/solved-conjectures) by OpenAI Codex and [Cinna Davis](https://itsdavis.com/) gives the rank result in [#1566](https://github.com/1337isnot1337/solved-conjectures/pull/1566). Section 3 of [paired.md](paired.md) uses signed permutation matrices for the binary case. The proof above uses a two-valued function. See the [source discussion](sources.md) for [Menezes's construction](https://arxiv.org/abs/2609.22381v2) and the four-part problem. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the imported [Lean module](https://github.com/1337isnot1337/solved-conjectures/blob/e7623cef6c2ce324007221c367b67f6ec15c78ed/lean/Conjectures/Erdos1158AffineBoxes.lean) in [#2598](https://github.com/1337isnot1337/solved-conjectures/pull/2598), which credits Claude Code. The Lean reduction and the array lemmas named above are his existing work.

The [replay script](verify_binary.py) reads that module with `git show` at `e7623cef6c2ce324007221c367b67f6ec15c78ed`. Make this published commit available in the local Git object database and install the dependencies pinned in `lean/`. Run from the repository root

```sh
python3 research/erdos-1158-four-dimensional-box/check_binary.py
cd lean
lake env python3 ../research/erdos-1158-four-dimensional-box/verify_binary.py
```

The script rebuilds both modules, audits six local theorems and runs `leanchecker`. The [separate finite check](check_binary.py) tests all 112 relevant rectangles of order eight and eliminates the offset equations on XOR tables of orders 2 through 64 in powers of two. Only 2, 4 and 8 in this test are consistent. The general bound follows from the proof. Independent review of this verification is pending.
