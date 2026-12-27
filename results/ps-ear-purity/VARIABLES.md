# PS-ear purity can first fail with three variables

OpenAI Codex and Cinna Davis, 27 December 2026 UTC.

Let a PS ear-decomposable complex have dimension $`d-1`$, $`n`$ vertices and h-vector $`h`$. Use [Klee and Nugent’s definitions](https://arxiv.org/pdf/1811.04059v1#page=2), interpreting an ear intersection as equality with the boundary. In a pure monomial order ideal with degree counts $`h`$ the number of variables would be $`h_1=n-d`$.

**Theorem.** If $`n-d\le2`$, the h-vector is always pure, for any number of added balls. For $`n-d=3`$ and each $`d\ge7`$ there is a counterexample with two added balls. In degree seven this gives a second example on ten vertices, with h-vector

```math
 (1,3,6,7,8,7,5,3).
```

This concerns [the PS question](https://github.com/1337isnot1337/solved-conjectures/issues/3097). The [dimension-five family](https://github.com/1337isnot1337/solved-conjectures/blob/990ba8615b837369dc9ea1bec41bbc4468a62ed9/research/stanley-pure-o-sequence/ps-dimension-five.md) uses four variables and already shows failure from dimension five on. The [two-ball lower bounds](https://github.com/1337isnot1337/solved-conjectures/blob/990ba8615b837369dc9ea1bec41bbc4468a62ed9/research/stanley-pure-o-sequence/ps-two-balls.md) cover the three-variable case through degree six. Here the negative result in three variables and the lower bound on the number of variables both have short proofs without computation.

## Two variables

Use the final vertex set $`V`$ throughout. Join with simplex boundaries on singleton blocks for every vertex missing from a piece. These factors have only the empty face. Each piece now has $`n-d`$ boundary blocks, since the rank of a join adds and a boundary on $`b`$ vertices has rank $`b-1`$. The sphere blocks partition $`V`$. For a ball there is also a nonempty simplex core, a minimal nonface of the preceding union. With just one boundary block, the first core would have to be all of $`V`$, impossible since its rank would exceed $`d`$. That case is just a sphere with h-polynomial $`[d+1]`$, where $`[b]=1+t+\cdots+t^{b-1}`$.

For two boundary blocks take the complements in $`V`$ of the facets collected so far. They are pairs. They start as the edges of the complete bipartite graph between the sphere blocks. Suppose they form the edges of a complete multipartite graph. A nonface meets every edge, so a minimal nonface is the complement of an entire part. The new core must be such a complement, leaving this part to be partitioned into the two new boundary blocks. The complements of the new facets are all pairs across that split. The graph remains complete multipartite.

Write the final part sizes as $`b_1,\ldots,b_r`$. The h-polynomial is

```math
 H=\frac{1-\sum_{i=1}^r t^{n-b_i}+(r-1)t^n}{(1-t)^2}.
```

For two initial parts this is $`[b_1][b_2]`$. Splitting a part of size $`b`$ into sizes $`c,b-c`$ adds $`t^{n-b}[c][b-c]`$, exactly the contribution of faces containing the new core. This proves the formula by induction.

On the $`d+1`$ consecutive positions $`0,\ldots,d`$, put $`r-1`$ marks separated and flanked by gaps of lengths $`b_i-1`$ in order. Mark $`s`$ stands for the degree-$`d`$ monomial $`x^s y^{d-s}`$. A degree-$`j`$ monomial with $`x`$-exponent $`u`$ occurs below a mark exactly when the interval from $`u`$ through $`u+d-j`$ meets a mark. The count of such monomials is therefore

```math
 j+1-\sum_i\max(0,j+1-(n-b_i)),
```

the coefficient of $`t^j`$ in $`H`$, for $`0\le j\le d`$. This proves purity. The complete multipartite description also exhibits these complexes as duals of rank-two matroids. There is no claim of novelty for matroid purity in this range. See also the [work on level complexes in codimension two](https://doi.org/10.1080/00927872.2026.2664042).

## The three-variable construction

Take disjoint sets $`B,D`$ of sizes $`3,d-1`$ and one further vertex $`a`$. Write $`V=B\cup D\cup\{a\}`$. Choose distinct $`b,u\in B`$, a four-set $`K\subseteq D`$ and a vertex $`v\in K`$. Set $`Q=V\setminus(K\cup\{a,b\})`$ and $`F=V\setminus\{a,b,u,v\}`$, of sizes $`d-3,d-1`$. Write $`\Delta`$ for simplex, $`\partial`$ for simplex boundary and $`\ast`$ for join. Use

```math
 \begin{aligned}
 S &=\partial B\ast\partial D,
 \\ E_1 &=\Delta\{a\}\ast\partial K\ast\partial Q,
 \\ E_2 &=\Delta\{a,b\}\ast\partial F.
 \end{aligned}
```

Each rank is $`d`$. A boundary face of $`E_1`$ misses $`a,b`$ and some element of $`K`$, so lies in $`S`$. The interior faces contain $`a`$ and are new. A boundary face of $`E_2`$ misses $`u,v`$ and at least one of $`a,b`$. Omitting $`a`$ puts it in $`S`$, and omitting $`b`$ puts it in $`E_1`$ because $`v\in K`$ and $`u\in Q`$. The interior faces contain $`a,b`$ and are new. The minimal nonfaces $`D`$ and $`\{a\}\cup K`$ violate matroid circuit elimination since their union minus $`v`$ lies in $`E_1`$.

The h-polynomial is

```math
 H=[3][d-1]+t[4][d-3]+t^2[d-1].
```

Its first five entries are $`1,3,6,7,8`$ and its last three are $`7,5,3`$.

## Why no three tops work

There would be three distinct maximal monomials, or tops, of degree $`d`$ in three variables. All six quadratics occur. If a top has all three exponents at least two, it has at least eight cubic divisors because one exponent is at least three. Suppose a top uses all variables with exponents $`p,q,1`$ and $`p,q\ge2`$. The square of the last variable must occur, and hence also a cubic multiple of that square. If $`p,q\ge3`$ the top alone already supplies seven other cubics. Otherwise the top is $`T=x^{d-3}y^2z`$ after renaming variables. It has six cubic and six quartic divisors. The only additional cubic must be $`z^2 w`$ for some variable $`w`$. Every extra quartic has a cubic divisor outside $`T`$, because $`d-3\ge4`$. This quartic must contain $`z^2`$, and every cubic divisor containing $`z^2`$ must be $`z^2 w`$. Thus the only possibility is $`z^2w^2`$. That would give at most seven quartics, contradicting eight.

Consequently a top using all variables must be of shape $`(d-2,1,1)`$. For any order of the three tops let $`k`$ count the new immediate divisors of a top in degree $`d-1`$. Its new divisors in degree $`d-2`$ number at most $`\binom{k+1}{2}`$, since both deleted factors must come from variables whose individual removal gives new divisors. Equality forces those variables to have exponents at least two.

If no top uses all three variables, the three mixed quadratics force three support-two tops using different pairs of variables. There are six immediate divisors counted with multiplicity and just five distinct ones. Hence two tops share an immediate divisor. The counts $`k`$ are $`2,2,1`$ in some order, and $`3+3+1=7`$ gives equality throughout. Starting with either of the two sharing tops forces each to have both exponents at least two. Sharing an immediate divisor then forces equal supports, a contradiction.

Finally suppose there is a full top $`T=x^{d-2}yz`$. It has three immediate divisors and four divisors two steps down. The last two tops have new immediate counts summing to two and must add three divisors two steps down. Thus their counts are two and zero in some order, since one each would add at most two. Two distinct full tops of the indicated shape cannot share an immediate divisor, so there is no second full top. A top with zero new immediate divisors adds no new proper divisors at all. The top with two must therefore supply both $`y^2`$ and $`z^2`$. It uses only $`y,z`$. It adds exactly three cubics to the four under $`T`$, so one of its exponents is two and the other $`d-2`$. It adds only three quartics to the four under $`T`$, contrary to $`h_4=8`$.
