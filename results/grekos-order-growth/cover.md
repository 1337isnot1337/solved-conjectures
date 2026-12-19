# A full sumset with holes in a signed sumset

**Lemma.** Let $`h\ge3`$ and $`v=h-1`$. There are an integer $`M>8h`$ and a set $`B`$ of residues modulo $`M`$, containing zero, such that

```math
vB=\mathbb Z/M\mathbb Z,\qquad
\big((v-1)B-(v-1)B\big)\cap[2h,6h]=\varnothing.
```

We identify the displayed interval with its residues. The proof adapts the [Haight–Ruzsa method as presented by Nathanson](https://arxiv.org/abs/1604.03015). We make each short signed sum zero in at least one prime coordinate. Every integer from $`2h`$ to $`6h`$ is nonzero in every coordinate we use.

## Labels and coefficient patterns

Take a finite product $`G`$ of fields $`\mathbb F_p`$ for distinct primes $`p>8h`$, viewed as an additive group. We construct functions $`f_1,\ldots,f_v:G\to G`$ satisfying

```math
f_j(0)=0,\qquad \sum_{j=1}^v f_j(x)=x\quad(x\in G).
```

Use the union of their images as $`B`$. This already gives $`vB=G`$. A signed sum with at most $`v-1`$ terms of either sign can be written

```math
\sum_{x\in G}\sum_{j=1}^v c_{x,j}f_j(x)
```

with integer coefficients. Choose a label $`(x,j)`$ for each occurrence and collect equal labels. The sum of the positive coefficients and the sum of the absolute values of the negative coefficients are each at most $`v-1`$. Call these the two bounds. Define the support to be the set of inputs $`x`$ whose coefficient vector $`c_x`$ is nonzero. Its size is at most $`2v-2`$.

Every nonzero vector $`c_x`$ subject to the two bounds is nonconstant. A nonzero constant vector costs at least $`v`$ on one side. Its unequal entries remain unequal modulo each allowed prime.

## Extension by one level

Start with one prime, $`f_1`$ the identity and the other functions zero. A sum of support size zero vanishes. Suppose every sum subject to the two bounds with support size at most $`\ell-1`$ has some zero coordinate. We extend the construction so that this holds for support size at most $`\ell`$.

List all coefficient patterns $`c`$ on the current $`G`$ satisfying the two bounds with support size $`\ell`$. This is a finite list. Adjoin a distinct new prime coordinate $`p_c>8h`$ for each pattern. In that coordinate choose, for every old input $`x\in G`$, a vector $`u(c,x)`$ over $`\mathbb F_{p_c}`$ with

```math
\sum_{j=1}^v u_j(c,x)=1,\qquad
\sum_{j=1}^v c_{x,j}u_j(c,x)=0.
```

If $`c_x`$ vanishes only the first equation matters. Otherwise the two linear equations are independent by nonconstancy. Define the new function $`f'_j`$ on inputs $`(x,z)`$, where $`z`$ lists the new coordinates, by retaining the old output $`f_j(x)`$ and using $`u_j(c,x)z_c`$ in coordinate $`p_c`$. Both requirements on the functions persist.

Consider any signed sum on the enlarged group with support size at most $`\ell`$. On projecting back to $`G`$, collect coefficients at equal projected labels. This preserves the two bounds. If the projected support has size at most $`\ell-1`$, an old coordinate is zero. Otherwise it has size $`\ell`$, and the supported inputs project injectively, since there were at most $`\ell`$ of them. The projected pattern $`c`$ occurs on the list. Each supported input contributes zero in its new coordinate $`p_c`$ by the second equation. The whole sum is therefore zero there.

Iterate through $`\ell=2v-2`$. The Chinese remainder theorem identifies the resulting product with the cyclic group modulo the product $`M`$ of its primes. Every sum of the specified form has a zero coordinate, proving the lemma. The [digit construction](blocks.md) uses the width of the missing interval to allow for carries.
