# Gyires's inequality under rank, moment or spectral bounds

**Lean status:** partial. [Lean covers](FORMALIZATION.md) both strict inequalities for non-flat matrices of rank at most two and order at least 16, assuming the [cut estimate](cut.md).

**Three partial theorems for Minc's Conjecture 20.** Let $A$ be a real nonnegative doubly stochastic matrix of order $n$, $d_n=n!/n^n$ and $J$ the matrix with all entries $1/n$. Each of the following hypotheses suffices.

- The [rank-two proof](#proof-in-orders-at-least-16) applies when the ordinary matrix rank is at most two.
- The [moment theorem](moment/small-entries.md) applies when $`\sum_{ij} A_{ij}^3\le a\sum_{ij} A_{ij}^2`$ for an absolute $a\gt0$. In particular, it suffices that every entry is at most $a$. This includes the normalized biadjacency matrix of every simple regular bipartite graph of sufficiently large degree. The proof supplies no numerical threshold.
- The [spectral theorem](centered/) applies when $`\|A-J\|_{\mathrm{op}}\le1/2`$. In orders at least two this bounds the second singular value of $A$.

Under any one of the three hypotheses we have

```math
\mathop{\mathrm{per}}(A)^2\ \ge\ d_n\,\mathop{\mathrm{per}}(AA^T),
```

with equality exactly at $J$. The same statement holds with $A$ replaced by its transpose. Hence

```math
4\mathop{\mathrm{per}}(A)^2\ \ge\ d_n\left(
\mathop{\mathrm{per}}(AA^T)+\mathop{\mathrm{per}}(A^TA)
+2\mathop{\mathrm{per}}(A^2)\right)
```

with the same equality case. This is [Gyires's original inequality](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf) on the stated classes. The unrestricted question remains open.

## Spectral bound

The [spectral proof](centered/) imposes no condition on the rank or the support. For example it applies to $`(J+B)/2`$ for every doubly stochastic $B$. Its [Gaussian trace bound](centered/TRACE.md) also applies to centered positive semidefinite perturbations of $J$ of operator norm less than one, even when the perturbed matrix has negative entries. The [source record](centered/AUDIT.md) describes the earlier bounds, the exact scalar checks and the limits of the numerical examples. This is a written proof without independent mathematical review or Lean verification.

**Related work.** [Wu and Peng, 13 December, Theorem 1](https://zenodo.org/records/25154575/files/main.pdf#page=2) cite this project and give a quantitative estimate on part of its spectral range. Write $`s=\|A-J\|_{\mathrm{op}}`$ and $`x=\|A-J\|_F^2`$. They bound both normalized Gram ratios by $`\exp(-x/1000)`$ when $`s\le1/4`$, or when $`s\le1/2`$ and $`x\ge6s^2`$. Their separate [shifted heat estimate](https://zenodo.org/records/25154575/files/main.pdf#page=1) also applies to some matrices with $`s>1/2`$.

## Moment theorem and determinant comparison

The [new argument](moment/small-entries.md) compares the two sides in logarithms. A [bound for the entropy of prescribed counts](moment/counts.md) gives a [lower estimate for the original permanent](moment/lower.md). A [Gaussian integral](moment/upper.md) controls the Gram permanent. The [bounded-norm comparison](moment/bounded.md) also applies to matrices with large entries when the sum of squares is bounded. It gives a comparison up to constants in that range. See the [sources and checks](moment/AUDIT.md). These are written results without independent mathematical review or Lean verification.

## Rank-two case

[Dev D. Goyal](https://raw.githubusercontent.com/dvgyl/math-and-theory/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex) proved the stronger contraction $`\mathop{\mathrm{per}}(AA^T)\le\mathop{\mathrm{per}}(A)`$ in rank two through order 15 and in several all-order classes. We use his finite-order theorem, including its strict squared inequality off $J$. **The rank-two contribution is the squared inequality for every remaining order** $`n\ge16`$, allowing arbitrarily many distinct rows and columns. We leave the all-order unsquared contraction open.

This is a written proof with [exact arithmetic checks](constants.py). See the [source and verification record](audit.md) and [issue 56](https://github.com/1337isnot1337/solved-conjectures/issues/56). The new argument has no independent mathematical review. The [research version](https://github.com/1337isnot1337/solved-conjectures/tree/d3b5a6f6f3058a288796c55f69872a8cebd8c1e4/research/minc/gyires-entropy) records the initial proof.

## Proof in orders at least 16

Write $M=\mathop{\mathrm{per}}(A)/d_n$ and $N=\mathop{\mathrm{per}}(AA^T)/d_n$. We prove $`M^2>N`$ off $J$. For vectors $u_i,v_i$ the permanent of their cross Gram matrix is the Fischer inner product of the two products of linear forms. Indeed, expand on monomials, giving each monomial of multi-index $`\alpha`$ squared norm $`\alpha!`$. A fixed matching of the indices of the variables occurs with just that multiplicity. Using the rows of $A$ and $A^T$ gives

```math
\mathop{\mathrm{per}}(A^2)^2\le
\mathop{\mathrm{per}}(AA^T)\mathop{\mathrm{per}}(A^TA),
```

so the assertion for $M^2$ applied in both directions suffices. The rank-one case forces $A=J$, where equality holds.

### Coordinates and reduction

We use Goyal's representation and fixed-mean reduction. The rows of a rank-two stochastic matrix lie on a line, since the row sum is one. Express each row as the convex combination with weights $x_i,1-x_i$ of the two end rows, and put $t=\sum_i x_i$, $p=t/n$, $V=np(1-p)$. The column sums force the end rows to be $y_j/t$ and $(1-y_j)/(n-t)$ for some $`0\le y_j\le1`$ with $`\sum_j y_j=t`$. Thus

```math
A_{ij}=\frac{x_i y_j}{t}+\frac{(1-x_i)(1-y_j)}{n-t}
=\frac1n+\frac{(x_i-p)(y_j-p)}{V}.
```

Every pair $x,y$ in the unit cube with this common sum gives a doubly stochastic matrix. Interchanging the two end rows if needed gives $`0<t\le n/2`$. Define

```math
\rho_x=\frac{\sum_i(x_i-p)^2}{V},\qquad
\rho_y=\frac{\sum_j(y_j-p)^2}{V},\qquad
Q=\rho_x\rho_y,\qquad w=\sqrt Q.
```

Both fractions lie in $`[0,1]`$ since $`x_i^2\le x_i`$ and likewise for $y$. The nonconstant singular value is $w$, and $`Q=0`$ exactly at $J$. For $`Q>0`$ write $`z=(x-p\mathbf1)/\sqrt{V\rho_x/n}`$. Then

```math
AA^T=J+\frac Qn zz^T,\qquad \sum_i z_i=0,\qquad \sum_i z_i^2=n.
```

Expanding the permanent according to the indices where the rank-one perturbation is used gives, with $e_j$ the elementary symmetric functions,

```math
N=\sum_{j=0}^n\binom nj^{-1} e_j(z)^2 Q^j.
\tag{1}
```

In each of $x,y$ it suffices to consider vectors whose coordinates in the open unit interval are all equal. Here are details for the squared target. At fixed $t$ minimize $`M-\sqrt N`$ on the compact parameter set. Vary two coordinates of $x$ with fixed sum. The product of the row forms is affine in the squared difference of these coordinates. Its Fischer norm divided by $`\sqrt{d_n}`$ equals $`\sqrt N`$ and is strictly convex in that squared difference if $y$ is nonconstant. Indeed the slope is a nonzero polynomial, while the value at the all-ones vector is constantly one, ruling out proportionality. Also $M$ is affine.

For two coordinates of $y$ with fixed sum, $M$ is again affine in their squared difference and so is $Q$, with positive slope when $x$ is nonconstant. In (1) there is no linear term. Its square root is the Euclidean norm of nonnegative multiples of $`1,Q,Q^{3/2},\ldots,Q^{n/2}`$, hence convex. It is strictly convex because both the constant and $Q$ coordinates of this vector have nonzero multipliers, using $`e_2(z)=-n/2`$. In both variations unequal interior coordinates would give an interior minimum of a strictly concave function. Consequently any nonflat global minimizer has the asserted form. The flat value is zero, so proving strict positivity on the nonflat reduced cases will also exclude all other equality cases.

### Comparing the estimates

Use the following three bounds, proved in the linked sections.

1. The [Gram bound](gram.md) is $`N\le (31/25)/\sqrt{1-Q^2}`$ for $`Q<1`$.
2. On the reduced vectors the [entropy bound](cut.md) gives $`2\log M\ge h(Q)`$, where $`h(Q)=15Q/(16(2-\sqrt Q))`$.
3. For independent sums $X,Y$ of Bernoulli variables with parameters $x,y$, write $S$ for the sum of their variances. We have $`S=V(2-\rho_x-\rho_y)\le 2V(1-w)`$. When $`w\ge427/500`$, the [probability bounds](counts.md) give

```math
V>\frac45,\qquad M^2\ge
\frac{V}{(103/100)^2(S+2/11)}.
\tag{2}
```

They also give $`M^2>N`$ directly for $`S\le1/10`$ in this range.

**First range.** Let $`q_0=73/100`$. At $`q_0`$ we have $`(31/25)/\sqrt{1-q_0^2}<\exp h(q_0)`$. This propagates to $`0<Q\le q_0`$ because at fixed $z$, $`(N-1)/Q^2`$ is nondecreasing by (1), whereas $`(\exp h(Q)-1)/Q^2`$ is decreasing. Indeed $`h<3/5`$ and

```math
\frac{Q h'}{h}=1+\frac{\sqrt Q}{2(2-\sqrt Q)}<\frac75,\qquad
\frac h{1-e^{-h}}\le\frac1{1-h/2}<\frac{10}7.
```

The product is less than two, proving the derivative assertion. Hence $`N<\exp h(Q)\le M^2`$.

**Second range.** Now $`Q>q_0`$ gives $`w>427/500`$. Assume $`S>1/10`$, so $`w<1`$. Put $`C=(31/25)(103/100)^2`$. For $`427/500\le w\le15/16`$ we have

```math
\sqrt{1-w^4}>C\left(2(1-w)+\frac5{22}\right)
             \ \ge\ C\,\frac{S+2/11}{V}.
```

The first inequality follows by squaring at the two rational endpoints and using concavity of the left side. For $`15/16\le w<1`$ use

```math
\frac{\sqrt{1-w^4}}{2(1-w)}>C\left(1+\frac{20}{11}\right)
    \ \ge\ C\left(1+\frac{2}{11S}\right).
```

The left side increases, as its square is $`(1+w)(1+w^2)/(4(1-w))`$. The check at $`15/16`$ suffices. Multiplying by $`2(1-w)\ge S/V`$ gives the required inequality again. In both cases (2) now exceeds the Gram bound. This proves strictness and completes the proof.

## Citation

If you use these results, please credit Gyires for the problem and Goyal for the earlier rank-two cases. Cite [Cinna Davis’s site](https://itsdavis.com/) and the specific argument you use, such as the [moment theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyires-rank-two/moment/small-entries.md), the [spectral theorem](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/gyires-rank-two/centered) or the [rank-two proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/gyires-rank-two), with the relevant [rank-two](audit.md), [moment](moment/AUDIT.md) or [spectral](centered/AUDIT.md) source record. Where author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).
