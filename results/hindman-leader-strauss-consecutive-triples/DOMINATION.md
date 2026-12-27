# A row extension of the Deuber–Hindman matrix

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`D`$ be the Deuber–Hindman matrix. We prove two consequences of the construction in *Finite subsums and sliding integer coefficients*.

1. There is a centrally image partition regular matrix $`M`$ with absolute row sums at most four such that $`D`$ does not image dominate $`M`$. This answers [Question 5.10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=22) of Hindman, Leader and Strauss negatively. The question is [5.11 in the preprint](https://arxiv.org/pdf/1408.2429#page=23).
2. There is a centrally image partition regular extension $`E`$ obtained by adjoining only rows to $`D`$ such that $`D`$ does not image dominate $`E`$. Thus $`D`$ is not image maximal, disproving [Conjecture 5.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=17).

## Definitions

All inputs have positive integer coordinates. Write $`\mathrm{Im}(Ax)`$ for the set of entries of $`Ax`$. A matrix is image partition regular (IPR) if, in every finite coloring of the positive integers, it has an image contained in one color class. It is centrally IPR if it has an image in each central set. This implies IPR, since one color class belongs to a minimal idempotent.

By [Definition 1.7 and the paragraph following it](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=5), $`A`$ image dominates $`B`$ if for every input $`x`$ there is an input $`y`$ with $`\mathrm{Im}(By)\subseteq\mathrm{Im}(Ax)`$. Image maximality of $`A`$ requires this for every IPR extension $`B`$ by rows, with no new columns.

In the [construction](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=4) of $`D`$, put an enumeration $`(B_j)_{j\ge0}`$ of all finite rational IPR matrices on disjoint successive blocks of columns. Write $`x^{(j)}`$ for the part of $`x`$ in block $`j`$. An entry of $`Dx`$ is a sum over a nonempty finite set of blocks, choosing one member of $`\mathrm{Im}(B_jx^{(j)})`$ from each block in the set. Every such choice occurs. This is the image formula immediately after Definition 1.6.

## A bounded matrix missing from one image

Take $`M`$ on columns indexed from one, with the following two rows for each $`i\ge1`$, written as forms on $`z`$.
```math
z_i,\qquad z_i+2z_{i+1}+z_{i+2}.
```
The theorem on sliding coefficients gives central IPR, and the sums of absolute values of entries in a row are one or four.

Color $`n\in\mathbb N`$ by $`\lfloor\log_2 n\rfloor\bmod 3`$. For each $`j`$, use finite IPR to choose an input for $`B_j`$ giving a finite nonempty image $`T_j`$ in a single color class. The class may depend on $`j`$. For $`a,b\in T_j`$ we cannot have $`2a\le b\le4a`$, since then the two floors differ by one or two.

Choose positive integers $`L_j`$ recursively with
```math
L_j>4\sum_{r\lt j} L_r\max T_r.
```
Multiplying the entire chosen input of block $`j`$ by $`L_j`$ gives one input $`x`$ for $`D`$. Its image $`S`$ consists of the sums
```math
\sum_{j\ge0}L_j u_j,\qquad u_j\in T_j\cup\{0\},
```
with nonempty finite support. Each such representation is unique. Moreover, any equality $`a+2b+c=d`$ with $`a,b,c,d\in S`$ holds separately in every digit $`u_j`$. Indeed, take the largest index $`j`$ where the two sides differ in that digit. The discrepancy there contributes at least $`L_j`$ in absolute value, since the digits are integers. The discrepancy from all lower indices is at most $`4\sum_{r\lt j}L_r\max T_r`$, since both sides are nonnegative and each is bounded by this quantity on those indices. This is impossible. The same argument for an equality of two sums proves uniqueness.

Suppose $`\mathrm{Im}(Mz)\subseteq S`$. Fix a block $`j`$ and let $`u_i`$ now denote the digit of $`z_i`$ in this fixed block. Then
```math
u_i\in T_j\cup\{0\},
\qquad u_{i-1}+2u_i+u_{i+1}\in T_j\cup\{0\}\quad(i\ge2).
```
If $`u_i>0`$, $`i\ge2`$ and both neighbors are at most $`u_i`$, the triple digit is in $`[2u_i,4u_i]`$, which is impossible. Thus any positive maximum of the digit sequence can occur only at the first index. A maximum exists because the digit set is finite. Consequently every block used anywhere must occur in $`z_1`$, so only finitely many blocks are used.

Within one such block, if positive digits occurred infinitely often, take the largest one occurring infinitely often. Far enough out, all larger digits have ceased. At a later occurrence of this digit both neighbors are at most it, again impossible. Each block is therefore eventually zero. Finiteness of the set of blocks forces $`z_i=0`$ eventually, a contradiction. This excludes every $`M`$ image from $`S`$, even allowing repeated input values.

## Adding rows on the original columns

For each $`i\ge1`$, select a block of $`D`$ equal to the finite sums matrix $`F_i`$ whose rows are all nonzero binary vectors of length $`i`$. These matrices are finite IPR by the first entries criterion in [Theorem 2.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6), and the selected blocks are distinct. Name the input in the first column of the selected $`F_i`$ block $`y_i`$. Adjoin to $`D`$ the rows
```math
y_i+2y_{i+1}+y_{i+2}\qquad (i\ge1)
```
to form $`E`$. No new columns have been used. These are new rows, since in the middle selected block the coefficient two is unavailable in $`F_{i+1}`$.

We verify central IPR of $`E`$. Fix a central set $`C`$ and a minimal idempotent $`e`$ with $`C\in e`$. Use the tuple construction of *Finite subsums and sliding integer coefficients* for the triple rows, taking $`h(i)=i+1`$ in (4). This expresses every $`y_i`$ as a sum of its own two tuple coordinates, disjoint as positions from those used by other $`y_k`$.

Group the other columns into auxiliary matrices as follows.

* For each remaining column in a selected $`F_i`$ block take a separate one-column matrix $`[1]`$.
* For every unselected block take $`B_j`$ itself.

Enumerate these finite IPR matrices. Choose one auxiliary input after each tuple, in the order of the enumeration. At each step maintain in $`C^*=\{s\in C:C-s\in e\}`$ every nonempty sum formed by choosing any subset of the individual tuple coordinates already chosen and at most one output from each auxiliary matrix already handled. Denote this finite set of sums together with zero by $`U`$. Initially $`U=\{0\}`$. Then
```math
G=\bigcap_{s\in U}(C^*-s)\in e
```
by the property of $`C^*`$ proved in the tuple construction. Since $`0\in U`$, we have $`G\subseteq C^*\subseteq\mathbb N`$.

At a tuple step, require all nonempty subsums of the new tuple to belong to $`G`$. Each requirement belongs to the tuple ultrafilter because the corresponding projection is $`e`$. Intersect them with the same finitely many conditions from (6) for the triple rows and the same growth conditions as before. This preserves the invariant and advances (6), which involves only tuples. At an auxiliary step recompute $`G`$ from the current $`U`$. The set $`G`$ is central, so [Theorem 2.2(d)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6) gives a positive integer input with all outputs of the next finite IPR matrix in $`G`$. This again preserves the invariant.

Now each selected block used by a row of $`D`$ contributes a nonempty subsum of its column inputs. Expanding each designated $`y_i`$ into its tuple coordinates gives no repetitions of positions. An unselected block contributes at most one auxiliary output. Thus every row of $`D`$ evaluates in $`C^*`$ by the invariant at some finite step. Every new row evaluates in $`C`$ by (6). This proves the required central IPR.

For every input to $`E`$, its image contains the $`M`$ image on the designated inputs, since $`D`$ already includes the singleton rows $`y_i`$. Hence the particular $`D`$ image $`S`$ constructed above contains no $`E`$ image. Conversely, $`E`$ image dominates $`D`$ by using the very same input on both matrices. We have a strict extension in the image domination order, obtained entirely by adding rows. Infinitely many rows are essential here by [Theorem 5.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=17).
