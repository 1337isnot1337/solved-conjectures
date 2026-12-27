# Positivity at every degree for a chain of divisors of six with a large common divisor of the pairings

This is a partial theorem toward [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). It uses the cluster-to-theta transport and two-alphabet inputs of the [divisors of six argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md), and the character and numerical hard Lefschetz inputs of the [absolute threshold](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/absolute.md).

**Theorem.** There exists an absolute $`N_0`$ with the following property. Take an integral compatible quantum seed with principal matrix $`B`$ and compatibility diagonal $`D=cD_0`$, where $`c`$ is a positive integer. Suppose that the entries of $`D_0`$ all belong to one of the two sets
```math
 \{1,2,6\}\qquad\text{or}\qquad\{1,3,6\}.
```
If some integer $`N\ge N_0`$ divides every entry of $`D_0B`$, then every normalized cluster monomial has nonnegative Laurent coefficients in every seed. There is no restriction on the rank, mutation word, frozen rows or degree.

In particular, for any fixed such $`D_0`$ and any integral $`B_*`$ skew-symmetrized by $`D_0`$, the assertion holds for every compatible seed with $`B=NB_*`$ for all sufficiently large positive integers $`N`$. The bound is uniform in $`B_*`$. This includes $`N`$ coprime to six. A large minimum absolute value of the nonzero entries alone is not the hypothesis.

## Proof

Use $`v^c`$ in place of $`v`$ in the factor calculations and work with widths divided by $`c`$. Thus the pairing is $`\Omega=D_0B`$. The divisibility by $`N`$ is preserved by every mutation, since the new entries are integer combinations of the old entries. Hence it holds at the seed where the expansion is sought.

Take $`N_0=3K`$ with $`K`$ from the absolute threshold. Use the same allowed widths, shifted letters and groups as in the divisors of six argument. A group at width $`p\in\{2,3\}`$ has alphabet a shift of $`[q]_v`$ with $`q=6/p`$, in the rescaled notation. We show the following stronger closure rule at every joint.

* Single letters are allowed at widths 1 and 6, and at the one intermediate width from the chosen set.
* Groups are allowed at both intermediate widths.

Initially the rule holds. In the six sorting cases the only way to require a **new** intermediate width for a single letter is the crossing of width one and a group at width $`p`$, with multiplicities divisible by $`p`$ and $`q`$ respectively. Indeed for equal intermediate widths the two-group rule either preserves groups or raises to six. For widths two and three at least one factor is a group, and the single-letter output, if intermediate, occurs only at a width that supplied a single letter. The rules for widths one and six, and for a group with six, preserve the stated list. These are the same factorizations as before, without the degree restrictions.

At the remaining crossing the input alphabets after expansion to width $`p`$ are shifts of $`[p]_v,[q]_v`$. Their multiplicities are $`pL,qM`$ for positive $`L,M`$. The number of arrows per pair in the sorting formula is
```math
 k=\Omega(\alpha,\beta)/p\ge N/p\ge K ,
```
since the positive pairing of the two integral charges is divisible by $`N`$. The absolute threshold applies with either order and either input type. Input shifts contribute only an overall shift to the output at fixed multiplicities by homogeneity. Thus for the output $`W`$ both $`W`$ and $`(v^2-1+v^{-2})W`$ have nonnegative coefficients. By the matching argument $`W`$ is a sum of shifts of $`[2]_v`$ and $`[3]_v`$. At width $`p`$ the shifted $`[p]_v`$ give letters of width one and the shifted $`[q]_v`$ give groups. This preserves the rule.

This proves closure to any desired height, so the ordered factor induction and final wall action in the divisors of six proof give the assertion for every coefficient. The argument gives no numerical value for $`N_0`$.

## A mutation-cyclic example

For $`D_0=\mathop{\mathrm{diag}}(1,1,1,6)`$ take
```math
 B=N\begin{pmatrix}
 0&1&-1&6\\
 -1&0&1&-6\\
 1&-1&0&6\\
 -1&1&-1&0
 \end{pmatrix}
```
with $`N\ge\max(N_0,3)`$ coprime to six. The matrix $`D_0 B`$ is skew-symmetric, and the principal-coefficients extension admits the compatible form
```math
 \begin{pmatrix}0&-D_0\\ D_0&B^T D_0\end{pmatrix}.
```
The [prime-power criterion via uniform blocks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/widths.md) leaves the quotient six here, so that test does not apply.

The leading three-by-three submatrix is cyclic with edge multiplicities $`N,N,N`$. For positive cyclic multiplicities $`x,y,z`$ the value $`x^2+y^2+z^2-xyz`$ is initially nonpositive. This forces $`xy>z`$ and its cyclic analogues. Mutation replacing $`z`$ by $`xy-z`$ preserves the value and the cyclic property. Thus every mutation inside that submatrix is cyclic.

For clarity, this submatrix has no reddening sequence. This is the positive radical vector argument of [Seven](https://arxiv.org/abs/1207.6265). Give each coordinate the positive multiplicity opposite that vertex. Under mutation at a vertex the new vector is obtained from the old by replacing that coordinate $`z`$ by $`xy-z`$. If $`C`$ is the current matrix of principal coefficient columns and $`C'=CE`$ its signed mutation, the involution $`E`$ negates the active coordinate and adds the contribution from one of its two neighbors. On this vector the contribution is $`xy`$ for either choice of sign. Thus $`C`$ times the current vector is constant and strictly positive. This precludes a matrix $`C`$ with all entries nonpositive.

Existence of a reddening sequence passes to principal submatrices by [Cao and Li, Lemma 4.9](https://arxiv.org/pdf/1712.00973#page=10), and every mutation-acyclic skew-symmetrizable matrix admits one, as recalled in [Tang's discussion of Markov extensions](https://hexagonmath.org/pdf/2610.00201v4#page=57). Hence the full example is outside the mutation-acyclic class as well.

This covers a family in unbounded degree. The general question still includes small common divisors and incomparable initial widths.
