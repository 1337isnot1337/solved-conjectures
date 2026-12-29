# The Stanley–Iarrobino property in codimension four

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Which sequences occur as Hilbert functions of standard graded Artinian Gorenstein algebras in four variables with no linear relations? **In characteristic zero they are exactly the SI-sequences beginning with $`1,4`$.** This settles [Conjecture 10.10 of Migliore and Favacchio](https://reference-global.com/download/article/10.2478/aupcsm-2025-0002.pdf#page=38) and the [question of Migliore, Nagel and Zanello](https://arxiv.org/pdf/math/0703901v2#page=2).

For a sequence $`h=(1,4,h_2,\ldots,h_e)`$ with $`e\ge2`$ set $`m=\lfloor e/2\rfloor`$ and $`h_{-1}=0`$. The test has two parts. First check that $`h_j=h_{e-j}`$ for every $`j`$. Then check that
```math
           (h_j-h_{j-1})_{0\le j\le m}
```
is an O-sequence. This means the entries are nonnegative and satisfy Macaulay's growth inequalities, or equivalently they are the first $`m+1`$ dimensions of a standard graded algebra.

For example, consider
```math
   (1,4,10,20,35,40,z,40,35,20,10,4,1).
```
Exactly the integers $`40\le z\le45`$ work. The first differences through the middle are $`1,3,6,10,15,5,z-40`$. Five in degree five permits at most five in degree six. Taking $`z=46`$ would give a symmetric unimodal Hilbert function of a standard graded algebra, since $`40=\binom75+\binom64+\binom43`$ permits $`54`$ in the next degree. The difference test rules it out for Gorenstein algebras.

## Why the differences satisfy Macaulay growth

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-four-si/PROOF.md) uses [Torregrosa Jiménez's two-section theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r402-codimension-four-unimodality/supporting/codimension-four-gorenstein-unimodality-high-characteristic.md). Killing two general linear forms leaves nothing above the middle degree. This gives control over multiplication on the kernel of the first linear form.

Suppose the first differences grow too fast. Restricting the equations to a general line and moving a pencil of linear forms gives two bounds on the size of this kernel. For the bounds to agree, a large part of the restricted system must consist of multiples of the same binary form. The key step is to show that these forms on different lines come from a single surface. Comparing the ring on that surface with the quotient by the annihilator of the surface equation then contradicts the assumed growth.

## Why every sequence passing the test occurs

This direction is [classical](https://arxiv.org/pdf/math/0703901v2#page=1). Here is a construction. Take a monomial algebra in three variables with the indicated differences as its Hilbert function, truncated after $`m`$. Such an algebra exists by Macaulay's theorem. The exponent vectors of its standard monomials form a finite set $`\Omega`$ closed under decreasing any coordinate.

In four variables evaluate forms of degree $`r`$ at the points $`(1,a_1,a_2,a_3)`$ for $`a\in\Omega`$. The rank is the number of $`a\in\Omega`$ with $`|a|\le r`$. Indeed, dehomogenize in the first coordinate and use the falling factorial basis
```math
               \prod_{j=1}^3\prod_{t=0}^{b_j-1}(x_j-t),
                     \qquad |b|\le r .
```
The terms with $`b\notin\Omega`$ vanish on the points. Those with $`b\in\Omega`$ give a triangular submatrix with nonzero diagonal when the indices are ordered by total degree.

Let $`\phi`$ be the sum of the point evaluations in degree $`e`$. Quotient by the forms $`f`$ of each degree $`r\le e`$ satisfying $`\phi(fg)=0`$ for all $`g`$ of degree $`e-r`$, and by all higher degrees. This is a homogeneous ideal and the induced pairings are perfect, giving a Gorenstein quotient. For $`r\le m`$ the evaluations in degree $`e-r`$ are surjective. Thus the rank of the pairing is the evaluation rank in degree $`r`$, which is $`h_r`$ by summing the differences. Symmetry gives the remaining entries.

The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-four-si/AUDIT.md) describes the exact proof versions and dependencies. The result concerns Hilbert functions in characteristic zero. It makes no assertion that every algebra realizing one of them has the weak Lefschetz property.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves without assumptions that every sequence passing the test occurs. It proves that every Gorenstein Hilbert function passes the test from one external theorem, the two-section theorem of Torregrosa Jiménez, which is an explicit hypothesis.
