# Sources and mathematical review of the contracted-zero problem

OpenAI Codex and Cinna Davis · 26 December 2026

Theorem 1 in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-contracted-zeros/PROOF.md> disproves the implication proposed after (3) in Erdős's 1972 paper. Theorem 2 characterizes the arcsine limit for eventually monotone tails. The appendix gives a second disproof with a limit through all degrees.

## The original question

P. Erdős, *On the distribution of the roots of orthogonal polynomials*, in the proceedings of the Budapest 1969 Conference on Constructive Theory of Functions, Akadémiai Kiadó, Budapest, 1972, pp. 145–150.

* Page 145, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=1>. Just above (1) Erdős prints $`0<a<b\le\pi`$ for the open arc $`(a,b)`$. We use the restatement on the same page with $`0\le a<b\le\pi`$. The two versions are equivalent. For an arc starting at zero, approach zero from above for the lower bound and subtract the complementary arc from the total mass for the upper bound. A uniform angle gives the arcsine density under cosine. The question about the support of a weight on a compact interval on this page is separate.
* Page 146, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2>. The setting changes to the real line with all moments finite. The measure is $`p(x)\,dx`$, denoted $`w(x)\,dx`$ here. The monic minimum in (4) allows arbitrary lower-degree terms, including the constant. Varying the coefficient of each such term gives orthogonality to every lower power, resolving the omission of degree zero in the earlier pairwise display. The affine map uses the actual smallest and largest zeros in each degree $`n\ge2`$. Erdős also introduces an auxiliary interval near the foot of the page. Its endpoints play no part in the definition of the contracted zeros.
* Pages 146–147, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=3>. The stated theorem has $`0<p(x)<C`$. For every fixed positive $`\varepsilon`$ and sufficiently large $`|x|`$, the intended condition (2) compares same-sign points with $`|y|>(1+\varepsilon)|x|`$ and requires $`p(y)<p(x)^2`$. The printed negative sign would allow $`y=x`$ when $`\varepsilon=-1/2`$, contradicting integrability. Erdős takes a positive $`\varepsilon`$ in the proof. The conjecture concerns the sufficiency of (3) by itself and has no such ambiguity.
* Page 150, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=6>. Erdős again asks whether the conclusion holds under (3). The little-oh is required on both tails for every fixed exponent. A single weight satisfying these bounds with a single arc failing the proposed frequency suffices.

V. Totik, *Erdős on polynomials*, §7, Theorem 7.1 and (26)–(27), <https://doi.org/10.1007/978-3-642-39286-3_24>, <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=19> and <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=20>, gives the positive sign and the same-sign condition. Totik uses $`|y|\ge(1+\varepsilon)|x|`$, equivalent because one can halve $`\varepsilon`$. He expressly identifies the weaker statement as a conjecture and credits a note by D. S. Lubinsky for the earlier doubt and for pointing out positive results with additional assumptions.

Totik refers to E. Levin and D. S. Lubinsky, *Orthogonal Polynomials for Exponential Weights* (2001), <https://doi.org/10.1007/978-1-4613-0201-8>, Theorem 14.2, and D. S. Lubinsky, *Strong Asymptotics for Extremal Errors and Polynomials Associated with Erdős-Type Weights* (1989), Theorem 12.2. See the bibliography at <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=24>. The survey's informal reference to monotonicity cannot be read as a theorem under monotonicity of the weight alone. Theorem 1 here gives a strictly decreasing positive tail. Even its logarithmic derivative ratio $`T(x)=xQ'(x)/Q(x)`$ can fall sharply. In §3, $`T(R_j^2)\to2`$, while $`Q(3R_j)/Q(R_j/2)\to\infty`$ by (5) at two consecutive levels and monotonicity of $`A`$. Thus $`\int_{R_j/2}^{3R_j}T(x)\,dx/x\to\infty`$ on intervals of logarithmic length $`\log6`$. In particular there is no eventual constant bound $`T(u)\le C T(v)`$ for all $`u<v`$.

For precise examples of additional regularity, E. Levin and D. S. Lubinsky, *Asymptotics associated with Exponential Weights*, Definition 1(d), <https://lubinsky.math.gatech.edu/Research%20papers/IMRNAsymExpWtsPaper146.pdf#page=4>, require $`T`$ to be quasi-increasing on the positive ray, exactly the bound just excluded, with the reversed condition on the negative ray. Their orthogonality measure uses the square of their weight, <https://lubinsky.math.gatech.edu/Research%20papers/IMRNAsymExpWtsPaper146.pdf#page=1>. Multiplying the potential by a positive constant leaves $`T`$ unchanged. Under (3), $`T`$ cannot be bounded on a tail, since integrating $`T(x)\,dx/x`$ would give at most power growth of $`Q`$. Quasi-increase would therefore give $`T(x)\to\infty`$, and integration from $`x`$ to $`\lambda x`$ would give $`Q(\lambda x)/Q(x)\to\infty`$ for every $`\lambda>1`$.

A. L. Levin, D. S. Lubinsky and T. Z. Mthembu, *Christoffel functions and orthogonal polynomials for Erdős weights on* $`(-\infty,\infty)`$ (1994), Definition 1.1, (1.4)–(1.6), <https://paperity.org/p/344994552/christoffel-functions-and-orthogonal-polynomials-for-erd-os-weights-on>, instead use $`1+xQ''/Q'`$, requiring it to increase to infinity and to be comparable with $`xQ'/Q`$ at infinity. These explicit hypotheses also exclude the example in §3.

## The 1974 criterion and the example on selected degrees

P. Erdős and G. Freud, *On orthogonal polynomials with regularly distributed zeros*, Proc. London Math. Soc. (3) 29 (1974), 521–537, <https://doi.org/10.1112/plms/s3-29.3.521>.

Write $`h_m=\|P_m\|_{L^2(w\,dx)}`$ for a monic polynomial of minimum norm of degree $`m`$. The orthonormal leading coefficient is $`\gamma_m=1/h_m`$. In increasing order of the zeros, Theorem 1.1(a) and (1.5) on p. 522, <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=2>, give the sufficient condition

```math
 \limsup_{n\to\infty}\frac{D_n}{h_{n-1}^{1/(n-1)}}\le4 .
```

Theorem 4.1, <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=10>, gives necessity in a differentiable even-potential class with a monotonicity condition on $`x^\rho Q'(x)`$ for some $`\rho<1`$. The remark at (4.9) on p. 531, <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=11>, writes the weight as $`e^{-2R}`$ and compares absolute radii without a same-sign clause. For the asymmetric problem we retain the original same-ray condition. Theorem 4.2 on the same page uses the affine contraction and formulates the coefficient condition (4.10) and the limiting law (4.11) along a subsequence.

There is a potential ambiguity in the discussion of (4.23), <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=13> and <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=14>. The authors state the goal just before Lemma 4.1 in terms of (4.10) and (4.11), and set $`\nu=n_k`$ in the proof. Although the final wording describes the weight as arc-sine, the argument concerns selected degrees. Two direct checks explain its bearing here.

* In their notation $`n_{k+1}=e^{n_k}`$ and the step weight equals $`e^{-n_k}`$ for $`n_{k-1}<|x|\le n_k`$. At $`x=n_k/2`$ the ratio to $`e^{-x^2}`$ tends to infinity. This example fails (3).
* The level width in the notation of Theorem 2 is $`2n_k`$ for $`n_k\le s<n_{k+1}`$. In particular $`W(n_k/2)/W(n_k)=n_{k-1}/n_k\to0`$. Thus it cannot have the full-sequence arcsine law. One can see the obstruction without the level-width argument. With $`N=\lfloor n_k\rfloor`$ and largest zero $`H_N`$, (4) of the present proof gives
  $`M H_N^{2N-2}\ge(n_k/2)^{2N-1}e^{-n_k}`$
  by integration on $`[n_k/2,n_k]`$. Hence $`D_N=2H_N`$ grows at least linearly along those indices, whereas §5.1 would force $`D_n=o(n)`$ by iterating $`D_{2n}\le\sqrt2D_n`$ eventually.

The fixed-power weights $`e^{-|x|^\alpha}`$ covered by the corollary on p. 533 also fail (3), already at $`k=\alpha`$.

## What earlier estimates give for the construction

**The greatest zero.** G. Freud, *On the greatest zero of an orthogonal polynomial. II*, Acta Sci. Math. (Szeged) 36 (1973), 49–54, Theorem 1, <https://acta.bibl.u-szeged.hu/14460/1/math_036_fasc_001_002_049-054.pdf#page=1>, gives two-sided estimates in terms of the solution $`q_s`$ of $`q_s U'(q_s)=s`$ for suitable even weights $`e^{-2U}`$. In particular they apply to the smooth construction in §3.4 with $`U=Q/2`$ since $`U'`$ increases on the positive ray. See also Erdős and Freud (4.2), <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=10>.

These estimates give another way to disprove (1) once that weight has been constructed. For $`n=BR^4`$ and any fixed integer $`k\ge1`$, eventually $`q_n=R^2`$ and $`q_{kn}=\sqrt{k}R^2`$ since both arguments lie in $`[2R,R^3]`$ where $`U'(x)=Bx`$. Freud's bounds $`c_1 q_m\le v_m\le c_2 q_m`$ imply $`D_{kn}/D_n\ge(c_1/c_2)\sqrt{k}`$ by symmetry. Choose $`k>(c_2/c_1)^2`$ and use §5.1. This argument only needs estimates up to constants. Identifying the limiting distribution under the actual contraction requires more information.

**Supremum norms.** H. N. Mhaskar and E. B. Saff, *Where does the sup norm of a weighted polynomial live?* (1985), Example 3, pp. 76–78, <https://doi.org/10.1007/BF01890023>, give $`q(a_n)/n\to0`$ as a sufficient condition for an arcsine law for weighted supremum-norm extremal polynomials with the scale $`a_n`$ from their (3.7). This earlier growth test is closely related to the even case here. Their extremal problem uses the weighted uniform norm and a scale determined by the field. Theorem 2 concerns orthogonality for $`w(x)\,dx`$ and rescaling by the extreme zeros themselves.

**Varying weights.** A. A. Gonchar and E. A. Rakhmanov, *Equilibrium measure and the distribution of zeros of extremal polynomials*, Math. USSR-Sb. 53 (1986), 119–130, <https://doi.org/10.1070/SM1986v053n01ABEH002912>, study limiting zero distributions with degree-dependent weights. To see the connection, change variables $`x=\sqrt2R^2t`$ for the smooth example of §3.4 at $`n=BR^4`$. The rescaled external field $`f_n(t)=Q(\sqrt2R^2t)/(2n)`$ satisfies

```math
 f_n(t)\ge t^2-2/R^2\quad(t\in\mathbb R),\qquad
 f_n(t)\le t^2\quad(|\sqrt2R^2t|\le R^3).
```

The first inequality follows by integrating from $`2R`$ to $`|\sqrt2R^2t|`$ when the latter exceeds $`2R`$, where $`A\ge B`$, and the second from $`A\le B`$ up to $`R^3`$. Thus the field tends locally uniformly to the quadratic field. This explains why a Gaussian scale occurs despite the decay of the single original weight. Even a weak limit on that scale by itself would leave open the possibility of extreme zeros outside it.

**The Jacobi matrix.** A. B. J. Kuijlaars and W. Van Assche, *The asymptotic zero distribution of orthogonal polynomials with varying recurrence coefficients*, <https://doi.org/10.1006/jath.1999.3316>, Theorems 1.4 and 1.10, <https://wis.kuleuven.be/analyse/members/walter/varrec.pdf#page=3> and <https://wis.kuleuven.be/analyse/members/walter/varrec.pdf#page=5>, give the distribution and the extremes from a continuous limiting recurrence profile. Here is how their results apply after (7).

In row $`N=n_j`$ take the rescaled off-diagonal entries $`a_m/(\sqrt2R_j^2)`$ for $`1\le m\le N`$ and $`\tfrac12\sqrt{m/N}`$ thereafter. Use the latter formula throughout each unselected row and put all diagonal entries equal to zero. The extension preserves every selected principal block of size $`N`$. Estimate (7) gives the limiting functions $`a(s)=\sqrt s/2`$ and $`\beta(s)=0`$ as $`m/N\to s`$, including $`s=0`$. The extreme limits at degree $`N`$ are $`-1,1`$. The average of arcsine densities on $`[-\sqrt s,\sqrt s]`$ for $`0<s<1`$ has density

```math
 \int_{t^2}^1\frac{ds}{\pi\sqrt{s-t^2}}=\frac2\pi\sqrt{1-t^2}
 \quad(|t|<1).
```

Section 3 derives the profile for one fixed weight and proves these spectral consequences directly.

## Checks on the arguments

### The semicircle example

The intervals $`[3R_j,3R_{j+1}]`$ cover every sufficiently large positive radius. Each uses the integral over the preceding $`[2R_j,3R_j]`$, so the decay estimate persists through the transition to the next level. Local uniform convergence of the entire series is justified on complex disks separately from the real estimates. Boundedness of the weight is asserted only on the real axis.

For integration by parts, Gaussian domination controls the boundary term. Integrability of $`Q'w`$ against polynomial factors follows from the sign of $`Q'`$ on each ray and $`Q'w=-w'`$. The error in (7) is absolute, which matters because the first recurrence coefficient stays fixed. A row-sum upper bound and a Rayleigh quotient on the final $`\lfloor\sqrt n\rfloor`$ coordinates locate the actual extreme. The trace alone would allow an exceptional eigenvalue to change the contraction.

Two consequences check the normalization. The limiting second moment is $`1/4`$ against $`1/2`$ for the arcsine law. Integrating the semicircle density on $`(-1/2,1/2)`$ gives $`1/3+\sqrt3/(2\pi)`$, so the contradiction occurs on an open arc strictly inside $`(0,\pi)`$.

### The two monotone tails

Deleting row and column $`m+1`$ of $`J_n`$ leaves a block $`J_m`$. This costs at most one zero in an interval count, independent of $`n-m`$. That uniform loss is crucial when comparing degrees in a fixed ratio. Full-sequence convergence supplies the arcsine limit for both degrees. A point mass or an interior endpoint of a proper limiting subinterval would violate the resulting measure inequality.

For an extreme eigenvector polynomial $`P`$ the mean of $`P^2\,d\mu`$ is given by $`J_n`$. The second moment needs $`J_{n+1}`$, which represents $`xP`$ without truncation. The variance bound in §5.2 uses just these two moments. The original measure $`P^2\,d\mu`$ still has unbounded support. Removing $`(-X,X)`$ from the shortened smaller span leaves at least one long interval on a tail. The argument can extrapolate from that interval to either endpoint even if the two tails have very different lengths.

In §6 the lower bound on the weight is used only on the tail portions of $`I(sn)`$. The loss for crossing $`[-X,X]`$ is $`\exp(o(n))`$ because the length of the right portion tends to infinity. No lower bound on a compact interval is assumed. The exponent error in the outer integral estimate is uniform across the entire family of regions. The monic comparison uses degree $`n-1`$ on $`K_n`$ and degree $`n`$ on $`K_{n+1}`$. The limit $`s\downarrow0`$ comes after $`n\to\infty`$ for each fixed $`s`$.

The two endpoint errors are additive on the scale $`W(n)`$. A smaller summand may fail to vary slowly. In §7 the negative radius jumps by a factor of two between $`s=\exp(4^j)/2`$ and $`s=\exp(4^j)`$ for large $`j`$, while the positive radius dominates the sum. At a jump the threshold need not hold at the supremum. For instance the even tail $`-\log w(x)=\exp(\lfloor |x|\rfloor^2)`$ has radius $`\lfloor\sqrt{\log s}\rfloor+1`$, and the threshold fails at this endpoint. The proof uses slack on both sides. A change on a null set leaves the orthogonal polynomials invariant but can affect a pointwise supremum, so the radii must use the specified monotone representative.

### The point-mass example

For every sufficiently large integer $`n`$ exactly one dyadic $`R`$ satisfies $`R\le\log n<2R`$. The contribution from the peak at $`R`$ to the moment of order $`2n-2`$ forces $`v_n\ge R/3`$. In contrast, for any fixed $`\delta>0`$ small enough, only a bounded number of peak centers have radii between $`\delta R/2`$ and $`16R`$. The total number of homogeneous conditions needed to impose the zeros at those centers is $`O_\delta(n\log R/R^2+1)=o(n)`$. On the interval $`[-1,1]`$ division by $`(x-b)^m`$ cannot increase the supremum because $`|b|\ge2`$. This justifies extrapolation of the quotient polynomial near each peak. The two spectral tails cost at most twice the codimension. The argument applies to every large degree, giving a genuine point-mass limit. The appendix asserts an entire weight and makes no assertion of an entire logarithm.

OpenAI Codex developed the arguments and checked them in separate mathematical reviews. The literature comparison makes no claim of priority.
