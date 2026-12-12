# Exact values from a prime-field quotient

**Theorem.** Let $`h\ge3`$. Suppose that $`G`$ is an infinite abelian group and $`G/(p\cdot G)`$ is infinite for a prime $`p`$ satisfying

```math
p=2\qquad\text{or}\qquad p\ge h-2.
```

Then $`S_G(h)=2h-1`$. In particular, for **every** infinite abelian group the formula holds at orders three, four and five. Indeed, [the reduction to a vector space](uniform.md) gives such a prime if some positive integral dilate has smaller cardinality than $`G`$, and [the symmetric construction](proof.md) applies otherwise. The value at two is already known.

## A common unmarked term

The upper bound is the [earlier project theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md). For the lower bound take a quotient onto $`V=\bigoplus_{i\ge1}\mathbb F_p`$ with infinite kernel as in the [uniform proof](uniform.md). Put $`H=h-1`$. We construct a set in $`V`$ containing zero, a fixed element $`y`$ and infinitely many marks $`b_i`$. Only the marks will have singleton fibers. Our requirements are

* every vector has a representation by $`h`$ terms with at least one unmarked term, and
* after removing $`b_i`$, the point $`b_i+y`$ has no representation by $`2H`$ terms.

Lifting all unmarked elements to full fibers gives the lower bound, since each of the indicated deletions loses an infinite fiber. The common term $`y`$ will allow a short alternative when two representations have different mark counts.

Begin with $`E=\{0,y,b_1,b_2,\ldots\}`$, where the nonzero elements are linearly independent with span $`W`$ of infinite codimension. We keep all marks fixed and add only unmarked elements. All lengths may be padded with unmarked zeros. We refer to the expression of a vector in $`W`$ using its basis with coefficients from zero through $`p-1`$ as its reduced word.

## Conditions

At each step the following conditions hold.

1. Each $`b_i+y`$ is omitted at length $`2H`$ when $`b_i`$ is removed.
2. Every sum of at most $`H-1`$ elements of $`E`$ in $`W`$ gives the reduced word after removing zeros and groups of $`p`$ identical elements.
3. Suppose two words of lengths at most $`H`$ have equal sum $`c`$ and differ in their multiplicities modulo $`p`$ at some mark. Then both words have length exactly $`H`$, and $`y-c`$ has a representation of length at most $`H-1`$ containing an unmarked term.

These conditions hold at the start by independence.

## Supplying a target

Take a vector $`z`$ without the required representation. If there is a mark $`b_i`$ and a word $`P`$ of at most $`H-1`$ old terms avoiding $`b_i`$ such that

```math
b_i+y=z+P,
```

choose any such pair. Here a word also denotes its sum. In this case set $`L=H`$ and $`s=z-b_i=y-P`$. Otherwise set $`L=h`$ and $`s=z`$. In both cases $`s`$ has no old representation of length at most $`L`$ containing an unmarked term. In particular it has no shorter representation, by padding.

Adjoin $`L`$ unmarked elements $`x_1,\ldots,x_L`$ of sum $`s`$. Choose the first $`L-1`$ independent modulo the span of $`E,z`$, and determine the last by the sum. Only finitely many dimensions beyond $`W`$ have been used at a finite step. Any linear combination of the new elements lying in the old enlarged span has all coefficients equal modulo $`p`$. The elements are therefore new and distinct. The one possible exception to distinctness, $`L=p=2`$, also works since $`s\ne0`$. The new block, together with the selected mark if any, supplies $`z`$.

Condition 2 persists because a nonzero common coefficient would need at least $`L\ge H`$ new terms.

## Preserving the omissions

Suppose $`b_j+y`$ now has a representation of length at most $`2H`$ avoiding $`b_j`$. Reduce the new counts modulo $`p`$. They are constant, and zero would give an old violation. A single copy of the block with $`L=h`$ contradicts the rule for choosing $`L`$. For $`L=H`$, a single copy gives

```math
b_j+P=Q,\qquad |Q|\le H,
```

where $`Q`$ is an old word avoiding $`b_j`$ and $`|Q|`$ denotes word length.

If the two sides have different mark counts modulo $`p`$, condition 3 expresses $`y-(b_j+P)`$ in at most $`H-1`$ old terms with an unmarked term. Adding $`b_j`$ expresses $`s`$ as forbidden. Otherwise $`P`$ contains at least $`p-1`$ copies of $`b_j`$. Write $`P=(p-1)b_j+R`$ with $`|R|\le h-p-1`$. Then $`s=y+b_j-R`$. If $`p=2`$, the length $`2+|R|`$ is at most $`H`$. For odd $`p`$ the presence of these copies forces $`p\le h-1`$. When $`p=h-1`$ the remainder is empty. When $`p=h-2`$ it has at most one term, whose negative needs at most $`p-1`$ copies. Again the length is at most $`H`$ and includes $`y`$.

The remaining possibility is two full copies, which requires odd $`p`$ and $`L=H`$. There is no room for other summands, so $`2P=y-b_j`$. The reduced word for this vector $`P`$ uses $`(p+1)/2`$ copies of $`y`$ and $`(p-1)/2`$ copies of $`b_j`$. Condition 2 implies $`p\le H-1`$. But $`s=y-P`$ then uses $`(p+1)/2`$ copies of each, giving a forbidden old representation of length $`p+1\le H`$.

## Preserving the short collision condition

Consider an equality as in condition 3. Cancel common new terms and remove multiples of $`p`$ new copies. If the remaining new coefficients vanish, the old condition applies. A mark discrepancy would require both old words to have length $`H`$, leaving no room for removed terms.

For a nonzero common coefficient, a residue other than one or minus one would require at least $`2L`$ positions. Equality in that count would leave no room for a mark. Interchange the two sides if needed to get residue one. Write $`X`$ for the sum of the $`v`$ new elements occurring $`p-1`$ times each on the right. The other $`L-v`$ each occur once on the left. With $`U,V'`$ the remaining old words, the equality reads

```math
s-X+U=V'-X.
```

Thus $`s=V'-U`$ has an old representation using at most

```math
|V'|+(p-1)|U|\le H-(p-1)v+(p-1)(H-L+v)
=H-(p-1)(L-H)
```

terms. This is possible only for $`L=H`$, with equality throughout and every term a mark. Indeed a shorter word could be padded and an unmarked term would already suffice. Consequently $`|U|=v`$, both sides have length $`H`$, and no terms were removed. The resulting word for $`s`$ is reduced, since $`p`$ equal terms could be removed. In particular the marks of $`U`$ are distinct and disjoint from those of $`V'`$.

Now $`P=y-s=y+U-V'`$ lies in $`W`$. Its reduced word consists of $`y`$, the $`v`$ marks in $`U`$, and the reduced word for $`-V'`$, with disjoint supports. Condition 2 and $`|P|\le H-1`$ give length at most $`H-2-v`$ for the last word. Since the common value is $`c=V'-X`$, we can represent $`y-c=y-V'+X`$ in at most $`1+(H-2-v)+v=H-1`$ terms including $`y`$. This proves condition 3.

Enumerate the countable space $`V`$ and treat each target in turn. A forbidden representation in the union would already occur at a finite stage. This completes the construction and the proof.
