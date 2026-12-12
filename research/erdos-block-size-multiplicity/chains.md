# A chain obstruction for the Erdős–Purdy problem

This is a partial result for [Erdős 734](https://www.erdosproblems.com/734) and [issue 780](https://github.com/1337isnot1337/solved-conjectures/issues/780). It rules out a way to vary the sizes in difference developments by truncating translates. It leaves general designs and the cyclic difference construction open.

Let a nontrivial pairwise balanced design on $`v`$ points have total incidence count $`I`$ and maximum block-size multiplicity $`M`$. Split its points into equal parts $`A,B`$ and a remainder $`Z`$. Fix a subfamily of distinct blocks which covers at least $`\eta v^2`$ ordered pairs of different points, where $`\eta>0`$. Partition the subfamily into ordered chains of blocks. Require consecutive blocks $`D,E`$ in a chain to satisfy

```math
 |D\cap A|=|E\cap B|.
```

Require each first block to have at most one point of $`B`$ and each last block at most one point of $`A`$. Write $`W`$ for the maximum sum of block sizes along a single chain.

**Theorem.** Under these conditions,

```math
 \eta^3 v^6\le 4W^2 I^2 (28I+8|Z|^2).
```

In particular, if $`|Z|^2\le C v^2/W^{2/3}`$ then $`M\gg_{\eta,C} v^2/W^2`$. For a balanced split with at most one omitted point, any proposed design with $`M=O(\sqrt v)`$ must therefore have a chain of mass $`\Omega(v^{3/4})`$ whenever such chains cover a positive proportion of pairs.

**Proof.** For any block $`D`$ write $`k_D=|D|`$, $`d_D=|D\cap A|-|D\cap B|`$ and $`z_D=|D\cap Z|`$. Assign weights $`1,-1,0`$ to points in the three sets. Expanding the square of their sum on each block and using the unique block through every pair gives

```math
 \sum_D d_D^2\le I,\qquad \sum_D z_D^2\le I+|Z|^2 .
```

Indeed, the off-diagonal contribution for the first sum is $`-|A|-|B|`$ by balance. For the second it is $`|Z|(|Z|-1)`$. Both diagonal sums are at most $`I`$.

Pad each chain with zero sizes at both ends. Let $`E_P`$ be the sum of squared successive differences of the padded sizes in chain $`P`$. For consecutive actual blocks we have

```math
 k_D-k_E=(z_D-d_D)-(z_E+d_E).
```

The square is at most four times the sum of the four squares. At either end the actual block satisfies $`k_D\le2+|d_D|+z_D`$, so its square is at most $`12+3d_D^2+3z_D^2`$. Each block participates in two differences. There are at most $`I/2`$ chains. Consequently

```math
 \sum_P E_P\le 8\sum_D(d_D^2+z_D^2)+12 I
 \le 28 I+8|Z|^2.
```

In a chain of maximum size $`m`$, telescope the squares from the starting zero to a maximum and use Cauchy–Schwarz. The sum of squares of adjacent sums is at most four times the sum of squares of the entries. Thus

```math
 m^2\le 2\sqrt{E_P\sum_{D\in P} k_D^2}\le 2\sqrt{E_P m W},\qquad
 \sum_{D\in P} k_D^4\le m^3 W\le4E_P W^2 .
```

Summing and applying Hölder on the subfamily gives the first assertion, since the cube of the sum of squares is at most $`I^2`$ times the sum of fourth powers. Dividing that assertion by $`v^6`$ shows that $`I W^{2/3}/v^2`$ is bounded below in terms of $`C,\eta`$. Finally, split sizes at $`T=\lceil(v^2/M)^{1/3}\rceil`$. Since $`M\le v^2`$,

```math
 I\le M T(T+1)/2+v^2/T\le 4M^{1/3}v^{4/3}.
```

The first term bounds small sizes and the second uses the ordered pair count on the larger blocks. Combining these estimates proves the assertion.

## Integer translates in a strip

Take $`q\ge2`$ columns of height $`h\ge2`$. Start with arbitrary templates, each a partial function from the columns to the integers. For each template take every integer vertical translate of its graph, intersect with the strip of heights $`1,\ldots,h`$, and retain the traces of size at least two. Suppose these retained traces occur without repetitions as blocks of a pairwise balanced design, and cover at least $`\eta (qh)^2`$ ordered pairs. Other blocks can be arbitrary.

If $`q\le h^3`$, then **some size occurs at least $`c_\eta h^2`$ times**. In particular this gives linear multiplicity for $`q`$ comparable to $`h`$. When the columns are themselves blocks and the translates cover all pairs across columns, the bound holds for all $`q,h`$. Indeed the crossing proportion is $`1-1/q`$, and for $`q>h^3`$ the columns already give the conclusion.

To prove the bound put $`H=\lfloor h/2\rfloor`$. Take the bottom $`H`$ levels as $`A`$, the next $`H`$ as $`B`$, and any remaining level as $`Z`$. Link the translates at shifts $`s`$ and $`s+H`$ of the same template whenever the first has at least two points of $`A`$. Exactly those points shift into $`B`$ in the second, so both blocks exist and all endpoint conditions hold. The links form finite chains since the shift increases. In a fixed residue class modulo $`H`$ every template point enters the strip at most $`\lceil h/H\rceil\le3`$ times. Thus $`W\le3q`$. Here $`|Z|^2\le q^2\le 3^{2/3}(qh)^2/W^{2/3}`$ by $`q\le h^3`$. The theorem applies.

There is no conclusion here about nontruncated cyclic translates. They can produce cycles, whose sizes need not fall to zero at endpoints.
