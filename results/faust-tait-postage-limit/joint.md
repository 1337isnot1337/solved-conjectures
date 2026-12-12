# Sparse simultaneous differences

Fix $`h\ge2`$ and a finite list of $`T\ge h+1`$ labels. We construct sets $`A_i\subseteq\mathbb Z/R\mathbb Z`$ for arbitrarily large $`R`$, of common size $`n\sim R^{1/h}`$. They will have both properties below.

* In every product on $`h`$ distinct labels, all but $`o(R)`$ inputs have a sum uniquely represented in that product.
* Let $`2\le r\le h`$, $`k_j\ge1`$ with $`\sum_{j=1}^r k_j=h`$, and let $`I_1,\ldots,I_r`$ be **pairwise disjoint** sets of labels with $`|I_j|=h-k_j`$. Put $`S_j=\sum_{i\in I_j}A_i`$. Then

```math
 \left|\{(s_1-s_r,\ldots,s_{r-1}-s_r):s_j\in S_j\}\right|
 =o(R^{r-1}).
```

The total number of inputs to this difference map is $`n^{h(r-1)}\sim R^{r-1}`$. For $`r=2`$ the [signed-sum construction](signed.md) gives the saving. Each pattern with $`r\ge3`$ will have a separate block. The list of patterns is fixed.

## Cyclic blocks from integer columns

First take any fixed integer columns $`v_i\in\mathbb Z^h`$ for which every $`h`$ distinct columns are independent. Let $`D`$ be a common multiple of $`h!`$ and the absolute determinants of all these square submatrices. For $`p\to\infty`$ with $`p\equiv1\bmod D`$, take the pairwise coprime moduli

```math
 m_l=p+lD \quad (0\le l\lt h),\qquad M=\prod_l m_l .
```

Any prime dividing a nonzero difference and a modulus would divide both $`D`$ and $`p`$. For each $`i`$ take as marks the simultaneous residues of $`v_i x`$ in the indicated rows for $`0\le x\lt p-H`$, with $`H`$ a fixed sufficiently large integer.

Every $`h`$-label sum is injective. Indeed, for a corresponding square matrix $`W`$ and diagonal $`\Lambda`$ of moduli, the kernel of $`x\mapsto Wx\bmod\Lambda`$ is

```math
 W^{-1}\Lambda W\mathbb Z^h=(pI+J)\mathbb Z^h,\qquad
 J=W^{-1}\mathop{\mathrm{diag}}(lD)W .
```

The displayed lattice is integral by the determinant divisibility, lies in the kernel and has the right index by invertibility of $`W`$ modulo every modulus and the Chinese remainder theorem. Take $`H`$ larger than every absolute row sum of every $`J`$. No nonzero kernel vector has sup norm below $`p-H`$. Thus the individual marks are also distinct and their number is asymptotic to $`M^{1/h}`$. This simple construction, with ordinary Vandermonde columns, will also supply the auxiliary labels in the [placement argument](placement.md).

## A defect in each pattern of length at least three

Fix the pattern and put $`d_j=h-k_j`$. In $`\mathbb Q^h`$ choose subspaces $`V_j`$ of dimensions $`d_j`$ containing a common line such that the sum of any two is the whole space. To do so, use a common coordinate line and in the remaining $`h-1`$ coordinates choose $`d_j-1`$ Vandermonde columns for each $`j`$, at distinct nodes over the entire list. For $`i\ne j`$,

```math
 (d_i-1)+(d_j-1)=2h-k_i-k_j-2\ge h-1 ,
```

because there is at least one other positive part.

Choose $`v_i`$ in $`V_j`$ for $`i\in I_j`$ and freely in $`\mathbb Q^h`$ for other labels, so that every $`h`$ columns are independent. For a prescribed selection of $`h`$ labels, every sublist has available spaces whose sum has dimension at least its length. This follows from the dimensions for sublists in one group, and from the full dimension otherwise.

Here is the elementary selection argument. For any list with these inequalities, if a nonempty proper sublist attains equality, choose independent representatives in it by induction and pass to the quotient by their span. The remaining inequalities follow by adjoining the tight sublist. If none attains equality, choose any nonzero representative of the last space and take its quotient. Dimensions decrease by at most one, so induction again applies. The singleton case is immediate. Thus each required determinant is a nonzero polynomial in the free coordinates. Their product has a nonzero evaluation over the rationals, by induction using the univariate root bound. Clearing denominators gives integer columns.

Take the cyclic block from these columns. Each $`I_j`$ spans $`V_j`$ since it is an independent list of the right length. The rational linear map on the $`h(r-1)`$ inputs taking the differences of the vector sums from the last vector sum has a nontrivial kernel. Indeed, all groups can simultaneously produce the same nonzero vector on their common line. Its rank is at most $`h(r-1)-1`$. All integer outputs before modular reduction have magnitude $`O(p)`$ per coordinate and are determined by at most $`h(r-1)-1`$ independent output coordinates. Consequently the number of simultaneous differences in this block is at most

```math
 O(p^{h(r-1)-1})=o(M^{r-1}).
```

## Combining the blocks

Take the signed-sum block and one such linear block for every remaining pattern, with every modulus tending to infinity. Use them as successive mixed-radix digits. In each digit take representatives from zero to one less than the modulus. The product of the moduli is $`R`$. No coprimality between blocks is needed.

For positive sums, a tuple whose digit sums are each uniquely represented modulo the respective modulus can be recovered starting with the least significant digit. After recovery of one digit the integer carry to the next is known. This proves uniqueness against *all* inputs for all but a vanishing fraction, by the fixed number of blocks. Multiplying the sizes gives $`n\sim R^{1/h}`$.

For a prescribed difference pattern, its own block of modulus $`M`$ produces $`o(M^{r-1})`$ possible outputs modulo $`M`$. Each has at most $`(2h+1)^{r-1}`$ lifts to ordinary integer differences of the digit sums. Keep all the inputs in the other blocks, costing $`O((R/M)^{r-1})`$ choices. These data determine the full simultaneous differences, including all carries. This proves the second property.
