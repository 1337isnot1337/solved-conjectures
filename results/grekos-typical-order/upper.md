# An upper bound on the typical order after one deletion

**Theorem.** Suppose $`A`$ is a set of integers bounded below and every sufficiently large positive integer is a sum of three elements of $`A`$. There are **at most two** elements $`a\in A`$ for which infinitely many positive integers fail to be sums of five elements of $`A\setminus\{a\}`$. All sums allow repetitions.

Consequently $`S(3)\le5`$ in [Grekos's notation, Sections 5–6](https://doi.org/10.5281/zenodo.8346384). Here $`S(3)`$ is the maximum over these bases of the limit superior of the least exact order of $`A\setminus\{a\}`$ as $`a`$ tends to infinity in $`A`$.

## Proof

Write $`B_a=A\setminus\{a\}`$ and $`jX`$ for the sums of exactly $`j`$ elements of $`X`$. Call $`a`$ bad if $`5B_a`$ misses infinitely many positive integers.

**Pair constraint.** For bad $`a`$ we have

```math
(a+B_a)\cap 2B_a=\varnothing.
```

Indeed, if $`a+x=p+q`$ with $`x,p,q\in B_a`$, take any sufficiently large $`z`$ and write $`z-2x`$ as a sum of three elements of $`A`$. We may suppose $`z-2x\ne 3a`$. Append the two copies of $`x`$ and replace each occurrence of $`a`$ together with one copy of $`x`$ by $`p,q`$. This puts every sufficiently large $`z`$ in $`5B_a`$.

Suppose there are three distinct bad elements $`b,c,d`$. Fix any $`e\in A\setminus\{b,c,d\}`$ and put $`U=\{c,d,e\}`$. Every pair of different elements of $`U`$ contains a bad element. Consequently

```math
u+x=v+y,\qquad u,v\in U,\quad u\ne v,\quad x,y\in A\setminus U
```

is impossible by the pair constraint, applied to whichever of $`u,v`$ is bad. We will use this observation twice.

**A missing five-term sum for the first deletion.** Choose a sufficiently large $`n\notin5B_b`$ and put $`r=n-b`$. For every $`v,u\in U`$, the integer $`n-v-u`$ belongs to $`3A`$. Each such representation uses $`b`$, since otherwise appending $`v,u`$ would give $`n\in5B_b`$. Thus

```math
r-v-u\in2A\qquad(v,u\in U).
```

In any fixed row $`v`$ of this symmetric array, at most one entry belongs to $`c+A`$. In fact, if two entries did, we would have $`r-v-c=u+x=u'+y`$ for distinct $`u,u'\in U`$ and some $`x,y\in A`$. They lie outside $`U`$ by the choice of $`n`$, a contradiction.

In column $`c`$ choose two different rows $`v`$ whose entries are outside $`c+A`$. For each of them we have both

```math
t_v=r-v-c\in2B_c,\qquad c+t_v\in3B_c.
```

For the first assertion no pair representing the entry can contain $`c`$. For the second, choose $`u\in\{d,e\}`$ in row $`v`$ with $`r-v-u\notin c+A`$. Then $`c+t_v=u+(r-v-u)\in3B_c`$.

**A missing five-term sum for the second deletion.** Fix the two rows and take $`m\notin5B_c`$ sufficiently large compared with $`n`$. For each selected $`v`$, write $`m-t_v`$ as a sum of three elements of $`A`$. At least one must be $`c`$ because $`t_v\in2B_c`$. At least two must be $`c`$ because $`t_v+c\in3B_c`$. It follows that

```math
x_v=m-t_v-2c=m-r-c+v\in A\setminus U.
```

For the two different rows $`v,w`$ this gives $`w+x_v=v+x_w`$, the same forbidden equality. This proves the theorem.

## Scope beyond the integers

The same proof works for any infinite abelian group $`G`$. More generally take an infinite subset $`T\subseteq G`$ such that $`(T+g)\mathbin{\triangle}T`$ is finite for every $`g\in G`$. If $`A\subseteq G`$ satisfies $`T\setminus3A`$ finite, then $`T\setminus5B_a`$ is infinite for at most two $`a\in A`$. In the proof, “sufficiently large” means in $`T`$ outside a finite set. Each required membership in $`3A`$ is after a fixed translation, and all the other exclusions are finite. Choose $`n`$ first, then $`m`$.

The bound of two cannot be decreased for groups in general. Take $`G=H\oplus(\mathbb Z/2\mathbb Z)^2`$ with $`H`$ infinite abelian, and take $`A`$ to consist of the copy of $`H`$ and the two coordinate vectors of the second summand. Every group element is the sum of one element of $`H`$ and at most two coordinate vectors, padded with zeros to three terms. Deleting either vector loses that whole coordinate at all orders. This example makes no sharpness assertion for the number of bad elements in the integer case.
