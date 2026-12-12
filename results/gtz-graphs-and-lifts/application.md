# Strict selection for fixed real lifts

The [power inequality](powers.md#application-to-complementary-affine-spaces) supplies the strict inequality needed in the [earlier Schur complement argument](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/gtz-real-submatrices/affine.md#from-the-two-energies-to-a-strict-selection). We give that argument here in all dimensions.

Let $`d,e\ge1`$, $`m=d+e+1`$, $`G=[a\ C]`$ with real $`m\times d`$ matrix $C$ and column $a$. Assume every $d$ rows of $C$ and every $`d+1`$ rows of $G$ are independent. Write $g_i$ for the transposed rows of $G$ and $`b=e_1\in\mathbb R^{d+1}`$. Fix strictly positive probabilities $p_i$.

**Selection theorem.** Give $g_i$ weight $`\alpha p_i`$ and append $`\sqrt{s}\,b`$ of weight $`1-\alpha`$. For all sufficiently small $`\alpha\gt0`$ this list has a strict [weighted GTZ selection](README.md#which-part-of-gtz-this-proves) for every $`s\gt0`$. On a fixed interval of positive length one may either include or omit the appended vector.

In the notation of the power inequality take $`h=2`$ and $`q=\mathbf 1`$. Let $w(S)$ denote the vertex of $`W=a+\mathop{\mathrm{im}}C`$ with zeros on $S$, and $z(T)$ the vertex of $`Z=\{z:C^Tz=0,\ a^Tz=1\}`$ supported on $T$. Write $`A(p)`$ and $`B(\mathbf 1)`$ for their respective minimum costs with these weights. Thus $`A(p) B(\mathbf 1)\lt1`$.

## From the two energies to a strict selection

Write $`H=\sum_i p_i g_i g_i^T`$. For a set $`J`$ of original columns put $`K_J=\sum_{i\in J}g_i g_i^T`$. Use the coordinate split $`(x,y)\in\mathbb R\oplus\mathbb R^d`$ and define

```math
f_J(\alpha)=\min_{y\in\mathbb R^d}
(1,y)^T(K_J-\alpha H)(1,y).
```

For $`|J|\in\{d,d+1\}`$ and small $`\alpha`$ the private block on $`x=0`$ is positive definite by the minor assumption. Thus the minimum exists and depends smoothly on $`\alpha`$ by solving a nonsingular linear system. Strict positivity of the whole form, with any multiple of $`bb^T`$ added, is equivalent to strict positivity of this minimum plus that multiple.

Choose $`S`$ attaining $`A(p)`$. At zero the minimizing vector has $`a+Cy=w(S)`$, so $`f_S(0)=0`$. Differentiating at the minimizing point, the derivative through $`y`$ vanishes by stationarity and $`f'_S(0)=-A(p)`$. Choose $`T`$ attaining $`B(\mathbf 1)`$. The restriction of $`W`$ to $`T`$ is exactly the affine hyperplane with dot product one against $`z(T)`$ on these coordinates. Its squared distance from zero gives $`f_T(0)=1/B(\mathbf 1)`$.

The strict inequality now gives

```math
\lim_{\alpha\downarrow0}\frac{-f_S(\alpha)}{\alpha}
=A(p)\lt \frac{1}{B(\mathbf 1)}
=\lim_{\alpha\downarrow0}\frac{f_T(\alpha)}{1-\alpha}.
```

Take any closed interval of positive length strictly between the limits. For all sufficiently small positive $`\alpha`$ each scale $`s`$ in that interval satisfies

```math
K_S-\alpha H+\alpha s bb^T\succ0,\qquad
K_T-\alpha H-(1-\alpha)s bb^T\succ0 .
```

The first inequality persists at every larger scale, the second at every smaller one. These are exactly the two choices in the selection theorem. ∎

## Consequence for lifts of arbitrary size

Take a spanning list of nonzero real columns $`v_j`$ of rank $`r`$ admitting weighted GTZ selection after any nonzero individual rescalings and at any positive probabilities. Give it positive weights $`\alpha_j`$ of sum one. At each column choose one of finitely many fixed templates $`(G,p)`$ as in the selection theorem. Replace that column by its group of columns and give the new group a private coordinate block of dimension $`d_j`$. In terms of linear forms the new columns act by

```math
a_i v_j^T x+(Cy_j)_i
\quad\text{with weight }\alpha_j p_i,
```

using the data of its template. If $`\max_j\alpha_j`$ is sufficiently small depending only on the finite template list, the new list has a **strict** weighted GTZ selection.

Indeed choose the two successful modes at a common scale $`s_j`$ for each group. Select a parent basis from the columns $`\sqrt{s_j}v_j`$ at weights $`\alpha_j`$. Use mode $`T`$ on chosen columns and mode $`S`$ on the rest. This uses $`r+\sum_j d_j`$ columns. Summing the strict local gaps at $`(v_j^T x,y_j)`$ and the nonnegative parent gap gives the desired global gap. At any nonzero argument some local pair is nonzero by spanning, so the result is strict.
