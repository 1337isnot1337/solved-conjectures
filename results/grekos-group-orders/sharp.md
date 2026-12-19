# A sharp construction in every prime characteristic

Fix a prime $`p`$ and $`h\ge2`$. Write $`H=h-1`$ and $`V=\bigoplus_{i\ge1}\mathbb F_p`$.

**Theorem.** There is a subset of $`V`$ containing zero, an unmarked nonzero element $`y`$ and infinitely many marked elements $`b_i`$ with the following properties.

1. Every vector is a sum of $`h`$ terms of the set, at least one unmarked.
2. After deleting $`b_i`$, the vector $`b_i+y`$ has no representation by $`2H`$ terms.

The [lift through a quotient](uniform.md) turns a single missed vector per mark into infinitely many omissions. The same $`y`$ works at every mark. We shall protect the sum with $`y`$ even for the new unmarked terms when $`p`$ is odd.

## Blocks

Begin with $`E=\{0,y,b_1,b_2,\ldots\}`$, taking all nonzero elements linearly independent with span of infinite codimension. Keep these marks fixed and add only unmarked elements. Call the nonzero elements of the current set **atoms**. A word is a list of atoms, also denoting their sum. The empty word has sum zero. We may pad with unmarked zeros when counting summands. A reduced word has each multiplicity less than $`p`$. Reduction removes multiples of $`p`$ copies of any atom without changing the sum.

Enumerate $`V`$. For a target $`z`$ without the required representation, we shall specify some old terms and a length $`L\ge2`$ for the remaining sum $`s`$, using $`h`$ places in all. Necessarily

* $`s`$ has no old representation of length less than $`L`$, by padding, and
* every old representation of length $`L`$ uses only marks.

Adjoin a block of $`L`$ unmarked atoms of sum $`s`$. Take the first $`L-1`$ linearly independent modulo the span of $`E,z`$, and determine the last by the sum. Only finitely many dimensions beyond the initial span have been used at any finite step. By substitution, any combination of the block with value in that enlarged old span has all its coefficients equal modulo $`p`$. Thus the atoms are new and distinct. Even at $`L=p=2`$ a coincidence would give $`s=0`$. The block supplies $`z`$.

**Characteristic two.** Always take $`L=h`$ and $`s=z`$. The omissions hold initially. A new representation of $`b_i+y`$ avoiding $`b_i`$, after reduction, must use exactly one whole block and at most $`H-1`$ old terms. Adding those same old terms to $`b_i+y`$ would give an old representation of $`z`$ using at most $`h`$ terms including $`y`$. This is impossible. So the union works.

## Two conditions for odd primes

Assume henceforth that $`p`$ is odd. At each stage we require

* **Omissions.** For every atom $`x`$, the value $`x+y`$ has no word of length at most $`2H`$ avoiding $`x`$.
* **Short words.** The only reduced words of length at most $`H`$ for zero and for each atom $`x`$ are the empty word and the singleton $`x`$, respectively.

Both hold initially by independence. Call a reduced word **light** if every multiplicity is at most $`p-2`$. The omissions are equivalent to the following single condition.

> Every reduced word for $`y`$ of length at most $`2H+p-1`$ is light.

Indeed, to a violating word for $`x+y`$ append $`p-1`$ copies of $`x`$ after reduction. Conversely remove all $`p-1`$ copies of a heavy atom from a violating word for $`y`$.

## Choosing the length

If no atom $`a`$ satisfies

```math
a+y=z+P,\qquad |P|\le H-1,\qquad P\text{ avoids }a,
```

take $`L=h`$, $`s=z`$. Otherwise choose any such pair and reduce $`P`$. For each atom occurring $`p-1`$ times in $`P`$, move it across as one positive term in $`z`$. Let $`t`$ be their number, and $`R`$ the light remainder. Thus

```math
z=a+\sum_{j=1}^t a_j+s,\qquad s=y-R,\qquad
L=H-t,\qquad r=|R|\le H-1-(p-1)t.
```

Here $`a_j`$ are the moved atoms. We call this a forced block. Writing $`y-R`$ with positive terms gives an old representation containing $`y`$, so

```math
1+(p-1)(H-1-(p-1)t)\ \ge\ 1+(p-1)r\ >\ H-t.
```

It follows that $`pt\lt H-1`$. In particular

```math
H\ge pt+2,\qquad L\ge(p-1)t+2,\qquad 3L>2H.
```

The bound $`3L>2H`$ also holds for an unforced block. Every block has length greater than $`(p-1)H/p`$.

## Short words persist

A new reduced representation of zero or an old atom with at most $`H`$ terms must use a whole block, and cannot use two since $`2L>H`$. Thus the block is forced. With $`x`$ the old target, possibly zero, we get $`s=x-W`$ for an old word $`W`$ of length at most $`t`$. This costs at most $`1+(p-1)t\lt L`$ positive terms, which is impossible.

For a new atom, a representation containing it reduces after cancellation to the zero case. A representation avoiding it must use $`p-1`$ copies of each of the other $`L-1`$ block members by the constant-coefficient property. The old remainder would then sum to $`s`$ and have length at most $`H-(p-1)(L-1)\lt L`$, again impossible.

## A collision lemma for earlier blocks

The difficulty with a single new block is that the two old words in an equality can have different lengths and multiplicities. We use the following fact about the set *before* adjoining a forced block with parameter $`t`$.

**Lemma.** Suppose two old reduced words with common sum $`c`$ differ at some atom and have respective lengths at most

```math
H-(p-1)t,\qquad H+t.
```

Then $`y-c`$ has an old representation of length at most $`H-1-t`$ containing an unmarked term, with zero padding allowed.

**Proof.** Cancel the common subword $`Z`$ of length $`j`$. The remaining words are disjoint. They cannot involve only the initial atoms by independence. Take the last earlier block on which they differ. Write $`L_0=H-t_0`$ for its length and $`s_0`$ for its sum, allowing $`t_0=-1`$ for an unforced block. The coefficient difference on this block is a nonzero constant $`\lambda`$ modulo $`p`$. Each member appears $`\lambda`$ times on the left or $`p-\lambda`$ times on the right, with $`1\le\lambda\le p-1`$.

First we show $`\lambda=\pm1`$ modulo $`p`$. Otherwise, interchange sides if needed so $`2\le\lambda\le(p-1)/2`$. Write $`U,V`$ for the remaining terms on the left and right outside this block, of lengths $`u,w`$. Then $`\lambda s_0=V-U`$. Counting members of the block gives

```math
L_0+\frac{u}{\lambda}+\frac{w}{p-\lambda}
\le\frac H\lambda+\frac H{p-\lambda}
\le\frac H2+\frac H{p-2}.
```

Indeed replacing one budget by $`H+t`$ and the other by $`H-(p-1)t`$ cannot increase the weighted sum, in either order. The second inequality follows by maximizing the convex function at the endpoints of $`[2,p-2]`$. For $`p\ge7`$ this contradicts $`L_0>(p-1)H/p`$. For $`p=5`$ we have $`\lambda=2`$ and $`u/2+w/3\lt H/30`$. But $`s_0=3V+2U`$ costs at most $`3w+2u\lt9H/30\lt L_0`$ terms from before that block. This too is impossible.

Orient the two sides so that $`\lambda=1`$. Denote their original budgets by $`H+\alpha,H+\beta`$, so $`(\alpha,\beta)`$ is a permutation of $`(-(p-1)t,t)`$. Write $`U,V`$ as above. Let $`X`$ be the sum of the $`v`$ members of the block used $`p-1`$ times on the right. Thus

```math
c=Z+s_0-X+U,\qquad s_0=V-U,\qquad
u\le t_0+\alpha+v-j,\qquad
w\le H+\beta-(p-1)v-j.
```

Let $`e`$ be $`u`$ minus the number of distinct atoms of $`U`$. Replacing a negative multiplicity $`-m`$ by $`p-m`$ saves $`p(m-1)`$ terms compared with using $`p-1`$ copies for each occurrence. Therefore

```math
H-t_0\le w+(p-1)u-pe
\le H+(p-1)t_0+(p-1)\alpha+\beta-p(j+e).
```

The first inequality holds because $`V-U`$ is an expression for $`s_0`$ from before its block. In particular, with $`D=t_0-j-e`$,

```math
D\ \ge\ -\frac{(p-1)\alpha+\beta}{p}
=\begin{cases}
(p-2)t & \beta=t,
\\ 0 & \beta=-(p-1)t.
\end{cases}
```

Hence $`t_0\ge0`$, so this earlier block was forced. Write $`s_0=y-R_0`$ with $`r_0=|R_0|\le H-1-(p-1)t_0`$.

Consider the word for $`y=R_0+V-U`$. Converting negatives costs a total, including $`R_0,V`$, of at most $`r_0+w+(p-1)u\le2H-1`$. Its reduction must be light by the old omissions. If any multiplicity in $`U`$ exceeds the corresponding one in $`R_0`$, the excess must be at least two. An excess of one would give multiplicity $`p-1`$ since $`U`$ and $`V`$ are disjoint. Thus at most $`e`$ coordinates of $`R_0-U`$ need $`p`$ added to make them nonnegative.

We now have $`y-c=R_0-U+X-Z`$. First realize $`R_0-U`$ as just described, then append $`X`$ and $`p-1`$ copies of each term of $`Z`$. The resulting length is bounded by

```math
\begin{aligned}
r_0-u+pe+v+(p-1)j
&\le H-1+\frac{\beta-p(p-2)D}{p-1}
\\ &\le H-1-t .
\end{aligned}
```

For the first inequality use $`(p-1)(u-v)\ge pe+j-t_0-\beta`$ from the lower bound on the length for $`s_0`$ and the upper bound on $`w`$. The last inequality uses the two bounds on $`D`$ and $`(p-2)^2\ge1`$.

If there is slack we pad with zero. If $`v>0`$ then $`X`$ supplies an unmarked term. In the remaining equality case we must have $`w+(p-1)u-pe=L_0`$. Thus $`V-U`$ as converted above consists entirely of marks, by the choice of $`s_0`$. In particular $`U,V`$ contain only marks. Since $`R_0=y-s_0`$ and $`y`$ is independent of the marks, $`R_0`$ contains an unmarked term. It survives subtracting $`U`$, and we need not reduce after appending the terms for $`-Z`$. This proves the lemma.

## Omissions for old atoms

Suppose a reduced word for $`x+y`$ of length at most $`2H`$ avoids the old atom $`x`$. It must use one or two copies of the entire new block by constant coefficients, the old omissions and $`3L>2H`$. Write $`Q`$ for the old remainder, which avoids $`x`$.

**One copy.** If $`L=h`$, then $`x+y=z+Q`$ with $`|Q|\le H-1`$, contrary to choosing an unforced block. For a forced block we obtain

```math
c=x+R=Q,\qquad 1+r\le H-(p-1)t,\qquad |Q|\le H+t.
```

The left word is reduced because $`R`$ is light. It differs from the right at $`x`$. The lemma gives $`s=y-c+x`$ in at most $`H-t=L`$ old terms including an unmarked term, a contradiction.

**Two copies.** Now the block is forced and

```math
2s+Q=x+y,\qquad |Q|\le2t.
```

At $`p=3`$ this gives $`x=R+Q+y`$, a word of length at most $`H`$. If $`x=y`$, we have $`R+Q=0`$, so $`s=y+Q`$ costs at most $`2t+1\lt L`$ terms. If $`x\ne y`$, the short-word condition shows that the multiplicity of $`y`$ in $`R+Q`$ is two modulo three. As $`R`$ is light, $`Q`$ contains $`y`$. Then $`s=(Q-y)-x`$ costs at most $`2t-1+2\lt L`$ terms.

Let $`p\ge5`$, and put $`d=H-pt\ge2`$, so $`L=(p-1)t+d`$. Division by two gives

```math
s=\frac{p+1}{2}(x+y)+\frac{p-1}{2}Q.
```

If $`x=y`$, replace the first part by $`y`$. If $`Q`$ contains $`y`$, cancel one such term against $`y`$ before division. Either case costs at most $`1+(p-1)t\lt L`$. If $`d\ge p+1`$, even the displayed formula costs at most $`L`$ terms including $`y`$. We may therefore assume $`x\ne y`$, $`Q`$ avoids both, and $`2\le d\le p`$.

We claim that

```math
2R+x=y+Q
```

holds coefficient by coefficient modulo $`p`$. Otherwise the last earlier block with a nonzero coefficient difference must contribute every one of its members. Its length is at least $`H-\lfloor(H-2)/p\rfloor=H-t`$ by the length bound. Yet the number of distinct atoms outside the initial set in this equality is at most

```math
r+1+|Q|\le H-(p-3)t.
```

For $`t>0`$ this is too small. For $`t=0`$, $`Q`$ is empty and equality in the count would require $`x`$ and the $`H-1`$ terms of $`R`$ to be distinct members of that one block. Their coefficients one and two are not constant, as $`H\ge2`$. If there is no such block, independence of the initial atoms proves the claim.

Consequently $`R`$ contains $`(p-1)/2`$ copies of $`x`$ and $`(p+1)/2`$ of $`y`$. On each other atom twice the count in $`R`$ is at least the count in the reduced $`Q`$. Hence $`p+|Q|/2\le r\le t+d-1`$. The cost of the division formula is at most

```math
p+1+(p-1)(t+d-1-p)=L+(p-2)(d-p-1)\lt L,
```

the final contradiction for old atoms.

## Omissions for new atoms

A failure at a new atom gives a reduced word for $`y`$ of length at most $`2H+p-1`$ with multiplicity $`p-1`$ at that atom, hence at every member of the block.

For $`p\ge5`$ an unforced block is too long. For a forced block,

```math
(p-1)L-(2H+p-1)
=(p-3)L-2t-p+1
\ge\big((p-3)(p-1)-2\big)t+p-5.
```

Only $`p=5,t=0,L=H=2`$ could fit. Then $`-s=y`$ and $`R=2y`$ with $`|R|\le1`$, impossible by the old omission at $`y`$ and $`y\ne0`$.

For $`p=3`$ an unforced block would leave no old terms, giving $`s=-y`$ already covered by two copies of $`y`$. For a forced block write $`2s+Q=y`$ with $`|Q|\le2t+2`$. Thus $`Q=y+s`$, and $`R+Q=2y`$ with $`r+|Q|\le H+1`$. By the old omission at $`y`$ this word contains $`y`$. Remove one copy and use the short-word condition at $`y`$. The original multiplicity of $`y`$ was two modulo three. Since $`R`$ is light, $`Q`$ contains $`y`$. This gives $`s=Q-y`$ in at most $`2t+1\lt L`$ old terms.

All conditions persist. Each target has been supplied when reached. A violation of any marked omission in the union would already occur at a finite step. This completes the proof.
