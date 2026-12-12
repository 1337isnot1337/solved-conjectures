# A basis with prescribed deletion orders

Fix $`h\ge3`$ and integers $`h\le k_i\le 2h-2`$ for $`i=1,2,\ldots`$. For an index set $`J`$ write

```math
k(J)=\max\bigl(\{h\}\cup\{k_i:i\in J\}\bigr).
```

We construct one basis and increasing marks $`b_i`$ giving [this exact order](README.md#definitions-and-quantitative-bounds) after any of the indicated deletions.

## The invariant

At a finite stage we have a cutoff $`R`$, a fixed set $`E\subseteq[0,R]`$ including zero, and the first $`s`$ marks in $`E`$. Zero is never marked. We have the [blocks](blocks.md) of these marks, with current period $`m`$ and ordinary residue set $`P`$. Except for the marks, all elements of $`E`$ are ordinary. Consider the provisional set

```math
A_R=E\cup\{n>R:n\bmod m\in P\}.
```

For every $`J\subseteq\{1,\ldots,s\}`$ we maintain

```math
k(J)\bigl(A_R\setminus\{b_i:i\in J\}\bigr)=\mathbb N_0.
```

We start with $`R=1`$, $`E=\{0,1\}`$, no marks and no restrictions. All future operations increase the cutoff without changing membership or mark status up to the old cutoff.

To **introduce a mark**, impose its [new block](blocks.md#one-more-block) on the ordinary tail. Below $`X`$ nothing changes. At and above $`X`$, the [transition argument](blocks.md#coverage-across-the-change-of-period) gives $`h`$ unmarked terms. Add the new mark and fix everything through it, retaining all ordinary tail elements up to that point. The invariant holds also for subsets containing the new index, since the earlier representations without the new mark still work and we can pad by zeros.

## Choosing rows for an omission

To make a gap after removing a current mark $`b_i`$, put $`b=b_i`$, $`k=k_i`$ and

```math
P_i=P\cup\{b_u\bmod m:1\le u\le s,\ u\ne i\}.
```

This includes **every** residue that can occur after removing $`b`$, in particular the other marks. All of them satisfy the block of $`b`$. Hence by [separation](blocks.md#separation-at-every-later-stage),

```math
b\notin(h-2)P_i-(h-3)P_i\pmod m.
```

A row is a list of labelled positions, each carrying one prescribed ordinary residue from $`P`$. For each $`y`$ modulo $`m`$, make the following two rows, using different labels for all positions even when residues coincide.

* If $`-y\notin(h-3)P_i`$, the first row has $`h`$ positions with sum $`y`$ modulo $`m`$. Otherwise it has $`h-1`$ positions with sum $`y-b`$ modulo $`m`$. In this latter case $`b-y\notin(h-2)P_i`$ by separation.
* The second row has $`k`$ positions with sum $`y`$ modulo $`m`$.

Such choices exist because $`(h-1)P`$ is full and $`0\in P`$. If $`b`$ is available, the first row can provide a sum in residue $`y`$ with $`h`$ terms, using $`b`$ once in the shorter case. The second row works regardless of the deletion.

Conversely, a sum of $`k-1`$ terms in residue zero **without** $`b`$ cannot contain all the positions of any row, with a separate summand for each position.

* The second row is too long.
* After a first row of length $`h`$, there are at most $`h-3`$ terms left, which would have to sum to $`-y`$. After one of length $`h-1`$, there are at most $`h-2`$ left and they would have to sum to $`b-y`$. Both are impossible by the row choices, since the remaining terms have residues in $`P_i`$ and can be padded by zeros. A row longer than the whole sum is already excluded.

For a separate operation to make a gap **before deletion** at order $`h-1`$, use just one row of length $`h`$ and sum $`y`$ for each residue $`y`$. All use only ordinary positions. A sum with $`h-1`$ terms cannot contain even one such row.

## Forcing an entire row

We use the digit device from the [concurrent work of mk03133-netizen, “Forcing a complete row”](https://github.com/mk03133-netizen/grekos-typical-order/blob/17d1c7818838ac4a7ff45554522099d06ba88e7d/PAPER.md#forcing-a-complete-row). In the two operations let $`r=k-1`$ or $`r=h-1`$, respectively. Set $`F=r+2`$. List all choices of one position from each row, and number these choices from $`0`$ to $`p-1`$. For a position $`u`$, permit a nonnegative integer quotient if its base-$`F`$ digit at each place $`d\lt p`$ is zero unless choice $`d`$ selected $`u`$. Higher digits are unrestricted.

Any row can supply any nonnegative quotient as a sum of permitted quotients, one per position. Assign each low digit to the selected position from that row and all high digits to any one position in the row.

Choose an even multiple $`H`$ of $`m`$ so large that

```math
H/(4h)>R+2hm.
```

Set $`N=H(F^p-1)`$. Keep all of $`A_R`$ below $`H`$. From $`H`$ through $`N`$ keep only ordinary integers $`x`$ matching at least one position, meaning that $`x`$ has its prescribed residue modulo $`m`$ and $`\lfloor x/H\rfloor`$ is permitted there. Above $`N`$ restore the full ordinary tail. The new cutoff is $`N`$.

Suppose $`r`$ surviving terms sum to $`N`$. Label each occurrence at least $`H`$ by one matching position, leaving smaller terms unlabelled. If no row has all its positions used, select an unused position from each. For the resulting choice $`d`$, every quotient has digit zero in place $`d`$, including the zero quotients of the unlabelled terms. The carry from the remainders modulo $`H`$ is at most $`r-1`$. The lower quotient digits together with this carry contribute at most

```math
r(F^d-1)+r-1=rF^d-1.
```

Thus the digit at $`d`$ of the total quotient is at most $`r-1`$, whereas $`N/H`$ has digit $`F-1=r+1`$ there. Hence some complete row occurs. Since $`N\equiv0\pmod m`$, the row exclusions give the desired omission, after removal of $`b`$ in the first operation and with no deletion in the second.

## Coverage during either operation

Targets below $`H`$ keep their earlier representations. For $`n\ge H`$ and deletion set indexed by $`J`$, take $`y=n\bmod m`$.

* At the operation for $`b_i`$, use the first row for $`y`$ if $`i\notin J`$ and the second if $`i\in J`$.
* At the operation before deletion, use the unique row for $`y`$.

Let $`\ell`$ be its length and $`c`$ the extra term $`b`$ when we use a first row of length $`h-1`$, or zero when no extra term is needed. In every case $`2\le\ell\le2h-2`$, $`0\le c\le R`$, and the row residues sum to $`n-c`$ modulo $`m`$. The total number of terms required, counting the mark if used, is at most $`k(J)`$.

Write $`n=S+HQ`$ with $`H/2\le S\lt 3H/2`$ and $`Q\ge0`$ integral. Split $`S-c`$ into $`\ell`$ integers in the prescribed classes, all in $`(R,H)`$. Indeed, their mean $`(S-c)/\ell`$ is greater than $`H/(4h)`$ because $`R\lt H/(4h)`$ and $`\ell\le2h-2`$. The mean is less than $`3H/4`$ because $`\ell\ge2`$. Choose the first $`\ell-1`$ terms within $`m`$ of the mean. The last is forced, has the right residue and differs from the mean by at most $`(\ell-1)m`$. Our choice of $`H`$ gives the claimed margins.

Distribute $`Q`$ among the positions of the row as above. Add $`H`$ times each assigned quotient to its corresponding term. The residues are unchanged and each term is unmarked, above $`R`$ and permitted wherever the digit restriction applies. The terms, together with $`b`$ if required, sum to $`n`$. Pad with zeros to $`k(J)`$ terms. This proves the invariant for the new cutoff.

## The infinite set

At step $`s=1,2,\ldots`$, introduce mark $`b_s`$, make an omission at mark $`b_{1+\nu_2(s)}`$, then make an omission at order $`h-1`$ before deletion. Here $`\nu_2(s)`$ is the exponent of two in $`s`$. The index is at most $`s`$, and every positive index occurs infinitely often.

Let $`A`$ be the union of the fixed prefixes. For any index set $`J`$ and target $`n`$, take a cutoff at least $`n`$. Use the invariant for the already introduced indices of $`J`$. The representation uses only terms at most $`n`$, no later mark can affect it, and zero pads it to $`k(J)`$ terms.

All omissions are permanent for the same reason. There are arbitrarily large gaps at order $`h-1`$ even before deletion. For each $`i\in J`$ the gaps at order $`k_i-1`$ after removing $`b_i`$ persist after all the other indicated deletions. The maximum defining $`k(J)`$ is attained because the values belong to a finite set. Zero is always present, so omissions at order $`k(J)-1`$ exclude every smaller order as well. This proves the assertion.
