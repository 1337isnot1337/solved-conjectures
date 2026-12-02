# Triple sign tests alone do not prove five-cable positivity

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is a counterexample to a matrix proof strategy, not a packing or a counterexample to the conjecture.

The [four-dipole argument](four-dipole-positivity.md) proves that the signed remainder is PSD from the following information alone: $`W`$ is positive definite, $`W-I`$ kills the ordered two-dimensional direction data, and every triple Schur complement $`V_T`$ of $`W`$ has at most one strictly positive entry among $`(V_T)_{ij},(V_T)_{jk},-(V_T)_{ik}`$ for $`T=\{i<j<k\}`$. Here the unused differences are freed. The same information does **not** suffice for five matching diameters.

## Exact construction

Set $`\theta_i=i\pi/5`$ for $`0\le i<5`$, and $`d_i=(\cos\theta_i,\sin\theta_i)`$. The ordered two-row determinants are all strictly positive. These can be the actual oriented directions of the five antipodal diameters of a regular decagon. The five-row matrix $`D`$ of these vectors satisfies $`D^{\mathsf T}D=(5/2)I_2`$ by summing the double-angle roots of unity. Thus $`P=I_5-(2/5)DD^{\mathsf T}`$ is the orthogonal projection onto the complement of the two coordinate lists. Put $`r_i=(-1)^i/\sqrt5`$. The sum $`\sum_i(-1)^i e^{i\theta_i}`$ is zero, since $`-e^{i\pi/5}`$ is a nontrivial fifth root of unity. Hence $`Pr=r`$. Define
```math
 K=P-\tfrac32 rr^{\mathsf T},\qquad W=I_5+\tfrac1{100}K.
```
The eigenvalues of $`K`$ are $`0,0,1,1,-1/2`$. In particular $`W`$ is positive definite, $`WD=D`$, but $`W-I_5`$ is not PSD.

## All the triple tests still pass

For $`i\ne j`$ and $`s=|i-j|`$, one has
```math
 K_{ij}=-\frac{2\cos(s\pi/5)+(3/2)(-1)^s}{5}.
```
For $`s=1,2,3,4`$ respectively, the signs are $`-,-,+,+`$, precisely the signs of $`-\cos(s\pi/5)`$. The smallest absolute value is $`(\sqrt5-2)/10`$, attained at $`s=1,4`$. In particular it is strictly larger than $`1/99`$ (for example $`\sqrt5>11/5`$). Let $`U`$ be the complement of any triple $`T`$ and put $`\epsilon=1/100`$. The Schur complement is
```math
 V_T=I_T+\epsilon K_{TT}
         -\epsilon^2 K_{TU}(I_U+\epsilon K_{UU})^{-1}K_{UT}.
```
The correction has operator norm at most $`\epsilon^2/(1-\epsilon)=\epsilon/99`$, since every subblock of $`K`$ has norm at most $`\|K\|=1`$. So every off-diagonal sign of $`V_T`$ is the sign of $`-\cos(|i-j|\pi/5)`$ there. For $`i<j<k`$, the first two tested entries are positive only if their respective angular gap exceeds $`\pi/2`$, so at most one can be positive. The third tested entry is positive only if the total gap is less than $`\pi/2`$, which precludes either of the first two. This checks all triples.

## Scope

The construction has the right ordered diameter directions and satisfies every tested three-dipole Schur sign inequality. It is not shown to be the response of any disk network or a packing contact graph. A successful five-matching positivity argument must use a stronger planar response property, geometric information about unit contacts, or avoid this positivity goal. This does not affect the established four-matching bound.
