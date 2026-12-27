# Connected components of the matrix incidence construction

Use $`K_m`$ and the steps $`I+btN_y`$ of the [trace argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/README.md). The following check rules out improving the exponent by retaining just one connected component of these graphs.

**Proposition.** Over a finite field of characteristic two, for $`m\ge 2`$, the steps with $`y\in Y\subseteq\mathbb F_q`$ and $`b\in\mathbb F_q`$ generate $`K_m`$ if and only if $`|Y|\ge 5`$.

In particular, for any subgroup $`H`$ of $`K_m`$ and any such set of at least five directions, the incidence graph on $`Hg`$ and the direction orbits is connected. A path between two points is a word in the steps, and every line contains a point.

## The first two coefficients

For $`1\le j\le m`$, call the image of the generated group intersected with $`I+t^j M_2(R_m)`$ under extraction of the degree-$`j`$ coefficient its image at level $`j`$. It is an additive subgroup of the traceless matrices by the determinant identity. Full images at each level give the whole group by successively cancelling coefficients.

For a word $`\prod_i(I+b_i tN_{y_i})`$, use the five moments

```math
u_s=\sum_i b_i z_i^s,\qquad z_i^2=y_i,\qquad 0\le s\le4 .
```

Square roots exist uniquely. The degree-one coefficient is

```math
\begin{pmatrix}u_2&u_0\\ u_4&u_2\end{pmatrix}.
```

The upper and lower off-diagonal entries of the degree-two coefficient are, respectively,

```math
\sum_{i\lt j} b_i b_j(y_i+y_j)=u_0u_2+u_1^2,\qquad
\sum_{i\lt j} b_i b_j y_i y_j(y_i+y_j)=u_2u_4+u_3^2.
```

Thus every word determines these five entries from the five moments and conversely. If there are fewer than five directions, the space of possible moment vectors has dimension at most four. The full group realizes all $`q^5`$ choices since the upper left entry and both off-diagonal entries can be assigned arbitrarily in positive degrees. This proves necessity.

For five or more directions a Vandermonde matrix makes the moments arbitrary. This gives the full level one and any off-diagonal pair at level two. To see the scalar part of level two, write $`[g,h]=ghg^{-1}h^{-1}`$. For two directions $`y\ne z`$, take $`A=bN_y,\ B=cN_z`$. Then

```math
AB+BA=\gamma I,\qquad \gamma=bc(y+z)^2 .
```

This is the degree-two coefficient of $`[I+tA,I+tB]`$, and $`\gamma`$ can be arbitrary.

## Level three

Assume $`m\ge3`$. Since $`A^2=B^2=0`$, the same commutator has degree-three coefficient $`ABA+BAB=\gamma(A+B)`$. Fix two directions and a nonzero $`\gamma`$, putting $`a=\gamma/(y+z)^2`$. Multiply the commutators for $`(b,c)=(b,a/b)`$ and $`(rb,a/(rb))`$, with $`r\ne0,1`$. Their degree-two terms cancel. Their degree-three sum is

```math
\gamma\left(pN_y+\frac{a(r+r^{-1})}{p}N_z\right),\qquad p=(1+r)b .
```

Choose $`r`$ and $`s`$ with $`r+r^{-1}\ne s+s^{-1}`$ in the allowed set. This is possible since $`q\ge 8`$ and each value has at most two preimages. For the same nonzero $`p`$ add the two expressions. The result gives every nonzero multiple of $`N_z`$ as $`p`$ varies. Subtraction now gives every multiple of $`N_y`$. Their off-diagonal pairs are independent.

For the scalar part, commute a step with an element obtained at level two. The degree-three term is $`AM+MA=\operatorname{tr}(AM)I`$ for a traceless level-two coefficient $`M`$. It can be prescribed freely for any fixed nonzero $`A=bN_y`$. This completes level three.

## Higher levels

Suppose levels through $`j`$ are full, with $`3\le j\lt m`$. Write an element at level $`j-1`$ as

```math
h=I+t^{j-1}M+t^jL+O(t^{j+1}).
```

Both $`M`$ and $`L`$ are traceless since $`2(j-1)>j`$. For $`g=I+tA`$, expansion of $`[g,h]-I=(ghg^{-1}-h)h^{-1}`$ gives

```math
[g,h]=I+t^j\gamma I+t^{j+1}(\operatorname{tr}(AL)I+\gamma A)+O(t^{j+2}),
\qquad \gamma=\operatorname{tr}(AM).
```

Indeed $`AMA=\gamma A`$, and the correction from multiplying the difference by $`h^{-1}-I`$ has order at least $`2j-1\ge j+2`$.

For each nonzero $`A=bN_y`$ choose $`M`$ to give $`\gamma=1`$. Multiply two such commutators for the same direction and two nonzero parameters. This cancels the level-$`j`$ term and gives the off-diagonal pair of $`(b+b')N_y`$ at level $`j+1`$. Any field element is such a sum. Two directions give every pair. Finally the commutator of a step with a level-$`j`$ element supplies the scalar coefficient at level $`j+1`$ exactly as at level three. This finishes the induction.

The five-direction assertion uses every step parameter for each selected direction. Restricting the parameters, changing the steps, or imposing local constraints on consecutive choices can give different graphs.
