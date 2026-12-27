# A ten-vertex counterexample to PS-ear purity

OpenAI Codex and Cinna Davis, 27 December 2026 UTC.

**Theorem.** In every dimension $`d-1\ge5`$ there is a PS ear-decomposable complex on $`d+4`$ vertices whose h-vector is not a pure O-sequence. Two balls after the initial sphere suffice. In dimension five the h-vector is

```math
 (1,4,9,11,10,6,3).
```

This disproves [Klee and Nugent, Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6). [Stanley’s matroid conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/336) stays open. The proof uses only the first three and last four coefficients. In particular it needs no search over monomials.

## The three pieces

We use [Definitions 1.1 and 1.2 of Klee and Nugent](https://arxiv.org/pdf/1811.04059v1#page=2). A PS sphere is a join of simplex boundaries. A PS ball is a join of a simplex and a PS sphere. Write $`\Delta U`$ for the simplex on $`U`$, $`\partial U`$ for its boundary and $`\ast`$ for join. The boundary of a ball replaces the simplex factor by its boundary.

Take disjoint sets $`B,C,D`$ of sizes $`3,3,d-3`$, together with a vertex $`a`$ outside them. Denote their full union, including $`a`$, by $`V`$. Choose distinct $`b,u\in B`$, a vertex $`c\in C`$, a three-element subset $`K\subseteq D`$ and a vertex $`v\in K`$. Set

```math
 Q=V\setminus(\{a,b,c\}\cup K),\qquad
 F=V\setminus\{a,b,c,u,v\}.
```

The sets $`Q,F`$ have sizes $`d-2,d-1`$. Use the sphere and balls

```math
 \begin{aligned}
 S &=\partial B\ast\partial C\ast\partial D,
 \\ E_1 &=\Delta\{a\}\ast\partial K\ast\partial Q,
 \\ E_2 &=\Delta\{a,b\}\ast\partial F.
 \end{aligned}
```

Each piece has dimension $`d-1`$. A boundary face of $`E_1`$ omits $`a,b,c`$ and at least one element of $`K`$. It belongs to $`S`$. Every other face of $`E_1`$ contains $`a`$ and is new.

Each boundary face of $`E_2`$ omits $`c,u,v`$ and at least one of $`a,b`$. If it omits $`a`$, it belongs to $`S`$. If it omits $`b`$, it belongs to $`E_1`$ since it misses $`v\in K`$ and $`u\in Q`$. Every other face contains both $`a,b`$, a pair missing from both earlier pieces. Thus each ball intersects the preceding union in precisely its boundary.

This complex fails matroid circuit elimination. Both $`\{a,c\}`$ and $`C`$ are minimal nonfaces, yet the union with $`c`$ removed is a face of $`E_1`$.

Write $`[j]=1+t+\cdots+t^{j-1}`$. In the defining sum of $`t^{|I|}(1-t)^{d-|I|}`$ over faces $`I`$, a boundary factor on $`j`$ vertices contributes $`[j]`$, and each new face of a ball uses its entire simplex factor. Thus

```math
 H=[3]^2[d-3]+t[3][d-2]+t^2[d-1].
```

Writing $`H=\sum_{i=0}^d h_i t^i`$, we have

```math
 (h_0,h_1,h_2)=(1,4,9),\qquad
 (h_{d-3},h_{d-2},h_{d-1},h_d)=
 \begin{cases}
 (11,10,6,3)&d=6,
 \\ (12,10,6,3)&d\ge7.
 \end{cases}
```

## Restricting the supports

A pure O-sequence counts monomials by degree in a finite set closed under divisors whose maximal monomials all have the same degree. Suppose $`H`$ counts such a set. Its three maximal monomials, called tops, have degree $`d`$ and together use four variables. They contain at least five of the six mixed quadratics since there are only four squares and $`h_2=9`$.

The support size of a top is its number of variables and equals its number of degree-$`(d-1)`$ divisors. Call these immediate divisors. Two distinct tops share at most one, since a common immediate divisor must equal their greatest common divisor. Call the tops adjacent in this case. Adjacent tops differ by moving one factor, so their support sizes differ by at most one.

Consider the tops in any order. A top contributing $`k`$ new immediate divisors contributes at most $`\binom{k+1}{2}`$ new degree-$`(d-2)`$ divisors. Indeed both deleted variables, with repetition allowed, must be among the $`k`$ choices giving new immediate divisors. Deleting any other variable puts the result under an earlier top. Equality requires that each of these $`k`$ variables have exponent at least two.

The three counts $`k`$ sum to six. An order with counts $`(2,2,2)`$ is impossible since $`3+3+3<10`$. Counts $`(3,2,1)`$ in any order require equality for all three since $`6+3+1=10`$.

### A top must use four variables

Suppose otherwise. At least one top uses three variables, since tops of support at most two contribute at most three mixed quadratics in total.

**Three tops of support three.** The nine immediate divisors counted with multiplicities must give six distinct ones. Thus all three pairs are adjacent and the shared divisors are distinct. Choose a pair with different supports, possible since all four variables occur. These tops have the form $`Lx,Ly`$ with $`L`$ using precisely the other two variables. The third top shares with them divisors of the form $`Lx/z`$ and $`Ly/w`$, where $`z,w`$ divide $`L`$. If $`z\ne w`$, the least common multiple of these divisors is $`Lxy`$ of degree $`d+1`$, which is impossible. Hence the third top is $`Lxy/z`$. For its support to have size three, $`z`$ has exponent one in $`L`$. Only one variable can occur squared anywhere, giving at most seven quadratics.

**Two tops of support three.** If the third has support two, it must be adjacent to one of the first two, since two repetitions are needed among the eight immediate divisors. Starting with the support-two top followed by that neighbor gives $`(2,2,2)`$. If the third is a pure power, the other two must be adjacent. Starting with them in either order gives $`(3,2,1)`$. Both therefore have all their positive exponents at least two. Adjacent tops with this property have identical supports. These and a pure power give at most three mixed quadratics.

**One top of support three.** To supply five mixed quadratics the other tops must have support two each and supply two different mixed pairs outside the triple. Neither can then be adjacent to the triple, since its two variables would have to be in the triple. The two smaller supports must be adjacent to account for the one repetition among seven immediate divisors. Taking the triple first and either of them next gives $`(3,2,1)`$. Both smaller tops have all positive exponents at least two, forcing identical supports, again impossible.

### The remaining possibilities

Let $`T`$ use four variables. There cannot be two such tops, since their union alone would have at least seven immediate divisors. A support-three top alongside $`T`$ would already bring the count to at least six. The third top would have to share every immediate divisor with one of the other two, hence have support at most two. It could not be adjacent to $`T`$, so would have to be a pure power adjacent to the support-three top. This is impossible.

The remaining tops thus have support at most two and share no immediate divisor with $`T`$. They must together have exactly two distinct immediate divisors. They are either two different pure powers or a pair $`x^d,x^{d-1}y`$.

Let $`z`$ be the number of exponents in $`T`$ at least two. At degree $`d-2`$, deleting two factors from $`T`$ gives $`6+z`$ possibilities. The other two tops together give just two, so $`z\ge2`$. Every exponent of $`T`$ is then at most $`d-4`$. The degree-$`(d-2)`$ divisors of the other tops each have an exponent at least $`d-3`$, so there is no overlap. Therefore $`z=2`$, and the exponents of $`T`$ are

```math
 (p,q,1,1),\qquad p,q\ge2,\quad p+q=d-2.
```

At degree $`d-3`$ the divisors of $`T`$ are counted by the cubic coefficient of $`[p+1][q+1][2]^2`$, by complementing exponents. There are ten if $`p=q=2`$ and at least eleven otherwise. The other two tops add two more distinct monomials at this degree. Indeed, pure powers contribute exponents $`d-3`$ exceeding every exponent of $`T`$. In the case $`x^d,x^{d-1}y`$, the only quadratic these tops can add to the eight from $`T`$ is $`x^2`$. Thus the exponent of $`x`$ in $`T`$ is one. Both $`x^{d-3}`$ and $`x^{d-4}y`$ are new since $`d-4\ge2`$.

This forces $`h_{d-3}\ge12`$ when $`d=6`$ and $`h_{d-3}\ge13`$ when $`d\ge7`$. Both contradict the computed coefficients, proving the theorem.
