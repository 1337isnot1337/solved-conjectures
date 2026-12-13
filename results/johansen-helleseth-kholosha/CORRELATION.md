# Distribution of the five-valued cross-correlation

[Gold sum](PROOF.md) · [Kloosterman identity](COMPANION.md) · [Exact checks](check_companion.py)

We give the distribution explicitly to make precise the consequence of the two identities in [Helleseth and Li, Open Problem 6](https://arxiv.org/pdf/2407.16072v1#page=19). We use the published four-variable count through its restatement in [Liu, Harrison and Luo, Theorem 7](https://arxiv.org/pdf/1309.5674v3#page=5). The frequency calculation below derives the amplitudes and multiplicities from the moments.

## The formula

Let $`n\ge5`$ be odd and $`k`$ coprime to $`n`$. Put $`h=2^n`$, $`s=2^{(n+1)/2}`$, $`L=\mathbb F_h`$, $`\psi(x)=(-1)^{\mathop{\mathrm{Tr}}_{L/\mathbb F_2}(x)}`$ and $`\sigma(x)=x^{2^k}`$. The decimation is

```math
d=(2^{2k}+1)(2^k+1)^{-1}\pmod{h-1}.
```

Both power maps are permutations since $`\sigma`$ and $`\sigma^2`$ have odd order and $`x\sigma(x)=1`$ forces $`\sigma^2(x)=x`$, then $`x=1`$, and likewise for $`\sigma^2`$. As a shift runs through a period, the cross-correlation values are

```math
-1+W(a),\qquad W(a)=\sum_{x\in L}\psi(x^d+a x)
=\sum_{y\in L}\psi(y\sigma^2(y)+a y\sigma(y)),\qquad a\in L^\times .
```

Indeed the nonzero $`x`$ run over the powers of a primitive element and shifting the first sequence multiplies its argument by $`a`$. Changing the choice of which sequence is shifted permutes the shifts. The substitution in the second sum is $`x=y\sigma(y)`$.

Use the three sums for the first generator

```math
G=\sum_{x\ne0}\psi(x^3+1/x),\qquad
K=\sum_{x\ne0}\psi(x+1/x),\qquad
C=\sum_{x\in L}\psi(x^3+x).
```

Define $`A=h+1+3G-2K-2C`$ and put $`\delta=s/4`$ if $`3\mid n`$, zero otherwise. Then the multiplicities $`N_j`$ of $`-1+j s`$ are

```math
\begin{aligned}
N_0&=h/2-1+A/16,
\\ N_{\pm1}&=\tfrac12\big(h/2-A/12\ \pm (s/2-2\delta)\big),
\\ N_{\pm2}&=\tfrac12\big(A/48\ \pm\delta\big).
\end{aligned}
```

In particular the distribution is independent of $`k`$. The smaller odd degree three has only the two mutually inverse generators and they give the same quadratic sums by trace invariance. In degree one there is just one shift.

## Moment derivation

The exponent in the second expression for $`W(a)`$, after taking the trace, is a binary quadratic form. Its polar radical consists of the solutions of

```math
\sigma^4(y)+\sigma^2(a)\sigma^3(y)+\sigma(a)\sigma(y)+y=0,
```

by moving conjugations across the trace pairing and then applying $`\sigma^2`$. Its dimension is at most four. For the elementary bound, a nonzero relation in $`1,\sigma,\ldots,\sigma^j`$ with leading coefficient nonzero has kernel dimension at most $`j`$ over the fixed field. If there is a nonzero solution $`u`$, substitute $`y=u z`$. The coefficients then sum to zero, so the new relation is one of order $`j-1`$ in $`\sigma(z)-z`$ by telescoping. Induct using the one-dimensional kernel of this last difference, starting at order zero.

The radical dimension is odd since an alternating form has even rank. It is therefore one or three. Squaring the character sum and summing over the difference of its two arguments gives zero or $`h`$ times the radical size, by orthogonality and linearity on the radical. Thus $`W(a)`$ belongs to $`\{0,\pm s,\pm2s\}`$. Also $`W(0)=0`$.

For $`j=1,2,3,4`$, let $`R_j`$ count ordered $`j`$-tuples $`y`$ in $`L`$ satisfying $`y\cdot\sigma(y)=y\cdot\sigma^2(y)=0`$, where the dot is the sum of coordinate products. Then

```math
\sum_{a\ne0} W(a)^j=\frac{h(hR_j-h^{j-1})}{h-1}.
```

Summing over all $`a`$ enforces the first equation, with $`h^{j-1}`$ solutions by the permutation property. The nonzero outputs of the second form occur equally often by common scaling of the coordinates. This proves the formula.

Clearly $`R_1=1`$ and $`R_2=h`$. To find $`R_3`$, split by the coordinate sum. At zero the tuple has form $`(x,y,x+y)`$, and the equations reduce to $`x=0`$, $`y=0`$ or $`x=y`$. This gives $`3h-2`$ tuples. For each nonzero sum normalize it to one. The rows $`y,\sigma(y),\sigma^2(y)`$ then form an orthonormal basis in dimension three. The next row $`\sigma^3(y)`$ is orthogonal to the last two and has norm one, so equals $`y`$. When $`3\nmid n`$ this is impossible, since all coordinates would belong to the fixed field.

When $`3\mid n`$ the coordinates are in the eight-element field. The columns are orthonormal as well, so each coordinate has absolute trace one in that field. No coordinate can be one, since its column would pair to one with any other column. The three entries must be distinct, hence a permutation of the three roots of $`X^3+X^2+1`$. These all work. The polynomial is irreducible over the binary field, its roots sum to one, and their pairwise products sum to zero. We have

```math
R_3=3h-2+(h-1)c,\qquad
c=\begin{cases}6&3\mid n,\\0&3\nmid n.\end{cases}
```

For $`R_4`$ at coordinate sum zero, write the tuple as $`(w,w+x,w+y,w+x+y)`$. The two equations again give $`x=0`$, $`y=0`$ or $`x=y`$, with $`w`$ free. At normalized sum one, [Theorem 7 cited above](https://arxiv.org/pdf/1309.5674v3#page=5) gives the count as $`h+1+3G_n(k)-2K'_n(k)-2C_n(k)`$. The first two sums are $`G,K`$ by our two proofs. The third is the known quadratic sum $`\sum_{x\in L}\psi(x\sigma(x)+x)=C`$, as recalled on [page 3](https://arxiv.org/pdf/1309.5674v3#page=3). Consequently

```math
R_4=h(3h-2)+(h-1)A.
```

The first four moments are now $`h,h^2,(2+c)h^2,(2h+A)h^2`$. The even moments give $`N_2+N_{-2}=A/48`$ and $`N_1+N_{-1}=h/2-A/12`$. The odd moments give $`N_2-N_{-2}=cs/24=\delta`$ and $`N_1-N_{-1}=s/2-2\delta`$. The total number of shifts is $`h-1`$. This proves the stated multiplicities.
