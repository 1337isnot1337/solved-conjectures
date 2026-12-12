# Almost unique sums with sparse signed sums

Fix integers $`h\ge2`$ and $`T\ge h+1`$. We use $`T`$ labels. All limits in this lemma keep both integers fixed.

**Lemma.** There are arbitrarily large integers $`Q`$ and sets $`A_i\subseteq\mathbb Z/Q\mathbb Z`$ of a common size $`n\sim Q^{1/h}`$ with these properties.

1. For every choice of $`h`$ distinct labels, all but $`o(Q)`$ input tuples have a sum uniquely represented in that product.
2. For any choice of $`h`$ distinct labels and signs including both plus and minus, the signed sumset has size $`o(Q)`$.

This extends the [two-label digit construction](https://github.com/1337isnot1337/solved-conjectures/blob/64c2960a0fb055a4624030c1a9952e9e24516041/research/erdos-819-quasi-sidon/sharp/sparse.md). The key for higher orders is to recover several digits simultaneously even though one congruence uses the even modulus one below a prime. The first column of an inverse matrix will be integral.

## Interpolation nodes

Take $`T-2`$ distinct positive integers $`a_i`$ with the following properties.

* For $`i\ne j`$ we have $`a_i-a_j\mid a_j`$.
* A distinguished value $`a_1`$ is divisible by all products of at most $`h-1`$ nonzero differences of the values.

For the first property, start with a positive singleton. Adjoin zero, then translate by a positive common multiple of all nonzero differences. This preserves the divisibilities for old pairs and gives them also for pairs involving the translated zero. At the last step use a common multiple of all the indicated products, which are unchanged by translation. Take the image of zero as $`a_1`$. For a singleton use 1.

Label two of the $`T`$ labels special for the duration of a block. The others are ordinary. At a digit position $`j`$ we prescribe a subset $`C_j`$ of $`h-1`$ ordinary labels. Assign the nodes to the ordinary labels bijectively, putting the distinguished node in $`C_j`$. The assignment may vary by position. Denote it by $`a_{i,j}`$ and put

```math
 G_j(X)=\prod_{i\in C_j}(X-a_{i,j}) .
```

We need three types of square integer matrices.

* For $`h-1`$ ordinary labels use the Vandermonde matrix with columns $`(1,a,\ldots,a^{h-2})^{\mathsf T}`$ at their current nodes.
* For $`h`$ ordinary labels use columns $`(1,a,\ldots,a^{h-2},G_j(a))^{\mathsf T}`$.
* For $`h-2`$ ordinary labels use columns $`(a,\ldots,a^{h-2})^{\mathsf T}`$. This case is empty for $`h=2`$.

All are nonsingular by the Vandermonde determinant, monicity in the second case, and nonzero nodes in the third. In the first two cases write $`W`$ for the matrix and $`e_1`$ for the first unit vector. Then $`W^{-1}e_1`$ is integral. In the first case the weights for evaluation at zero are

```math
 \lambda_i=\prod_{l\ne i}\frac{-a_l}{a_i-a_l}
```

over the selected nodes, and every factor is integral. For the second case these same weights on the $`h`$ nodes give $`(1,0,\ldots,0,G_j(0))^{\mathsf T}`$. To obtain $`e_1`$, subtract from each weight

```math
 \frac{G_j(0)}{\prod_{l\ne i}(a_i-a_l)}.
```

This is the leading-coefficient functional in Lagrange interpolation multiplied by $`G_j(0)`$. Divisibility follows because the product defining $`G_j(0)`$ includes the distinguished node.

## Positions, moduli and linear decoding

Let $`u`$ tend to infinity. Give each unordered pair of labels $`u`$ blocks in which that pair is special. In each block list the $`\binom{T-2}{h-1}`$ choices of $`C_j`$, each twice consecutively, then add one extra position using any choice. List the blocks consecutively. Their positions total $`D=O_{T,h}(u)`$. Within a block, $`j^-`$ and $`j^+`$ denote cyclic predecessor and successor. Only these subscripts wrap.

Let $`K`$ be a common multiple of all nonzero absolute determinants from the finite matrix list above. Choose $`(h-1)D`$ distinct primes in $`[u^8,2u^8)`$, all in a single interval of length $`u^5`$ and all in one residue class modulo $`K`$. This follows from the prime number theorem and pigeonholing into $`u^3`$ intervals and then $`K`$ classes. At position $`j`$ use primes $`p_j`$ and $`q_{j,l}`$ for $`1\le l\le h-2`$. Write

```math
 r_j=p_j-1,\qquad R=\prod_j r_j,\qquad
 Q=R\prod_j\left(p_j\prod_{l=1}^{h-2}q_{j,l}\right).
```

The factors $`R`$ and the individual primes are pairwise coprime. Indeed, each $`r_j`$ is even and smaller than twice each odd prime. Also $`R^h/Q\to1`$, since each of $`O_{T,h}(u)`$ ratios differs from one by $`O(u^{-3})`$.

Fix one of the matrices $`W`$ at position $`j`$. For types one and two the first row has modulus $`r_j`$. The power rows use the corresponding $`q_{j,l}`$ and the final polynomial row, when present, uses $`p_{j^+}`$. Let $`\Lambda`$ be the diagonal of these moduli. Then

```math
 W^{-1}\Lambda W=r_j I+J,\qquad
 J\ \text{integral},\qquad \|J\|_\infty=O_{T,h}(1+u^5),
```

where the matrix norm is maximum absolute row sum. In fact, subtract the common residue of the primes times the identity from $`\Lambda`$. Every row except possibly the first now has a diagonal entry divisible by $`K`$. The remaining contribution is integral by $`W^{-1}e_1\in\mathbb Z^{\dim W}`$ when the first modulus is $`r_j`$. The norm estimate follows from the fixed matrices and the closeness of all moduli.

The kernel of $`X\mapsto WX\bmod\Lambda`$ on integer vectors equals $`W^{-1}\Lambda W\mathbb Z^{\dim W}`$. Indeed this lattice is in the kernel and has index $`\det\Lambda`$. The residues can be specified independently by the Chinese remainder theorem, since each prime exceeds all fixed nonzero entries in magnitude and the row modulo $`r_j`$ consists of ones. Thus the kernel has this very index. Every nonzero vector in it has sup norm at least $`r_j-\|J\|_\infty`$.

Consequently the residues determine a digit vector uniquely among those with components between $`u^6`$ and $`r_j-1-u^6`$ for all large $`u`$. The same uniqueness holds in the larger box with margin $`u^6/2`$. In particular a bounded perturbation of an interior vector still lies in a box of uniqueness.

## The sets

For each label $`i`$ and all digits $`0\le x_j\lt r_j`$, take one element of $`A_i`$ having residue

```math
 \sum_{j=1}^D x_j\prod_{a\lt j}r_a\pmod R .
```

At each position assign the following additional residues.

* At $`q_{j,l}`$, an ordinary label uses $`a_{i,j}^l x_j`$ and both special labels use zero.
* At $`p_j`$ take a primitive root $`g_j`$. The two special labels in this block, ordered once and for all, use $`g_j^{x_j}`$ and $`-g_j^{r_j-1-x_j}`$ respectively. An ordinary label uses $`G_{j^-}(a_{i,j^-})x_{j^-}`$.

This specifies the sets uniquely and each has size $`n=R`$.

## Decoding a sum of distinct labels

Write $`z_j`$ for the mixed-radix digits from the observed sum modulo $`R`$. For the $`h`$ inputs put

```math
 \sum_i x_{i,j}+e_j=z_j+r_j e_{j+1},
 \qquad e_1=0,\qquad 0\le e_j\le h-1 .
```

Carries run through the entire list of digits in its ordinary order. Omit inputs outside the margin $`u^6`$ in any position. The total omitted fraction is $`O_{T,h}(u^{-1})`$. In each block the incoming carry is known.

**No special labels.** At each position use the second matrix. Its first observation is $`z_j-e_j`$ modulo $`r_j`$. Its last observation is at $`p_{j^+}`$. Linear decoding gives the digits and the outgoing carry.

**Two special labels.** Throughout the block first recover the $`h-2`$ ordinary inputs using just the power rows and the third matrix. Their contributions can now be subtracted everywhere. Proceed in digit order. For the two special digits $`x,y`$ the known incoming carry gives $`s=x+y\bmod r_j`$. The remaining prime observation is

```math
 g_j^x(1-g_j^{r_j-1-s})\pmod{p_j}.
```

Except when $`s=r_j-1`$ it recovers $`x`$, hence $`y`$ and the new carry. Omit that exception at every such digit. It costs at most $`\sum_j1/r_j=o(1)`$ of all inputs.

**One special label.** The $`h-1`$ ordinary labels occur together twice consecutively as the prescribed subset. At the two successor positions $`a,a+1`$ the prime observations therefore give the special digits directly. By the extra final position, these successors are consecutive without wrapping.

We can find $`e_{a+1}`$ before knowing $`e_a`$. Indeed, compare any two possible incoming carries $`e,e'`$ at $`a`$ with interior ordinary digit vectors $`x,x'`$. After the special digit has been removed the first matrix gives

```math
 W x'\equiv W x+(e-e')e_1\pmod\Lambda .
```

The integer vector $`x+(e-e')W^{-1}e_1`$ has margin at least $`u^6/2`$ for large $`u`$. Uniqueness in this larger box gives equality with $`x'`$. The sum of the ordinary digits therefore changes by exactly $`e-e'`$, so the outgoing carry is unchanged.

Use the known carry to recover the ordinary digits at $`a+1`$ with the first matrix. At every subsequent position the preceding ordinary digits are known. Subtract their shifted contribution to recover the special digit, then the ordinary digits and next carry. On reaching the end, save the outgoing carry and start at the first position using the block's original incoming carry and the now known final ordinary digits. Process the prefix through $`a-1`$. This fixes $`e_a`$ and recovers the ordinary digits at $`a`$.

This proves injectivity on the retained inputs. To ensure uniqueness against the entire product discard any retained input sharing its image with an omitted one. At most as many more inputs are lost.

## Sparse signed sums

Choose two labels occurring with opposite signs. In their special blocks, up to a common sign, the contribution to the mixed-radix integer at position $`j`$ uses $`x_j-y_j`$ and that at the prime uses $`g_j^{x_j}+g_j^{r_j-1-y_j}`$. The unordered pair $`\{x_j,r_j-1-y_j\}`$ determines both. Neither digit contributes to another prime or power row. There are only $`r_j(r_j+1)/2`$ such unordered choices with repetition. Keep all other inputs in order. Thus the image size is bounded by

```math
 R^h\prod_{j\ \mathrm{in\ the\ chosen\ blocks}}
 \frac{r_j+1}{2r_j}\le R^h(3/4)^u=o(Q).
```

The count applies to the full sets, with no digit omissions.
