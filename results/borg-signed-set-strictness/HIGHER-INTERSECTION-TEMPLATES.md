# A support-uniform allocation for higher-intersection templates

14 December 2026. Structural partial toward [Borg’s higher-intersection signed-set conjecture](https://staff.um.edu.mt/peter.borg/publications/t-int_ss.pdf), Conjecture 2.1. It does not resolve arbitrary t-intersecting traces. The t=1 strictness proof is tracked separately in #2278. Direct written self-audit, no independent review or priority claim. Compare [Filmus’s weighted complete intersection theorem](https://arxiv.org/abs/1610.00756) for the full-cube problem and Borg’s signed-trace compression. The additional statement here is simultaneous domination over every restriction of one template, with the same allocation.

Fix t≥1, r≥0, and a template core C of size t+2r. A trace is accepted when it contains at least t+r coordinates of C. For every base support S and every p with 0<p≤1/(t+1), an independent p-choice from S satisfies
```math
\Pr(|T\cap C|\ge t+r)
\le p^t\frac{\binom{|S\cap C|}{t}}{\binom{t+2r}{t}}.
```
The right-hand side is the uniform average of the probabilities of containing each specific t-subset of C, including probability zero for a subset not contained in S. Thus the same allocation works across arbitrary base supports and positive weights on those supports.

**Proof on restrictions.** The case r=0 is equality. Set n=t+2r, s=t+r and m=|S∩C|; write F_m=Pr(Bin(m,p)≥s). If m<s there is nothing to show. For s≤m≤n, deleting one uniformly chosen trial gives
```math
F_{m-1}=F_m-\frac{s}{m}\Pr(\mathop{\mathrm{Bin}}(m,p)=s).
```
The ratio of successive probabilities at and above s is at most r/[t(s+1)]: the numerator m−s is at most r, the denominator s+1 is a lower bound, and p/(1−p)≤1/t. For r>0 this bound is strictly less than r/s. Summing the geometric majorant gives F_m/Pr(Bin(m,p)=s)<s/t. It follows that F_(m−1)≤(1−t/m)F_m, strictly when F_m>0. Consequently F_m divided by choose(m,t) is increasing over the relevant restrictions, and is bounded by its value at m=n. Ranges where choose(m,t)=0 were already handled by the zero left-hand side.

For the full core, increase r by one and add two independent p-trials. If X has the old binomial law with parameters t+2r and p, the difference between new and old success probabilities is
```math
p^2\Pr(X=s-1)-(1-p)^2\Pr(X=s).
```
Since the ratio of the two binomial masses (s over s−1) is ((r+1)/(t+r)) times p/(1−p), this difference is nonpositive whenever p/(1−p)≤(r+1)/(t+r), as is guaranteed by p≤1/(t+1). It is strictly negative if p<1/(t+1). The initial value at r=0 is p^t. This proves the restriction estimate and its strict form for r>0 and p<1/(t+1), whenever m≥t gives a positive averaged-star comparison.

**Signed consequence and limitation.** Take uniform k-label signings, p=1/k, and apply Borg’s standard t-preserving shifts toward label 1. If the resulting traces are contained in one such template, the estimate bounds their total size by a convex average of fixed signed t-stars, even with arbitrary positive external weights per support. When k≥t+2, a nontrivial template r>0 gives a strict inequality provided the compressed family is nonempty: some occupied support has m≥s and its estimate is strict. For r=0, equality forces the compressed family to be a full t-star. Reverse shifts preserve this conclusion at k≥3: if the shift center is in the fixed t-star, its other t−1 signed coordinates are unchanged and the two possible preimages choose a label consistently along the residual disjointness graph. Any two residual assignments have a common disjoint neighbor by choosing, on a fixed residual support, a label distinct from the at-most-two labels seen at each coordinate. The case when the shift is not at a fixed coordinate preserves all fixed labels directly. This is an equality statement for templated compressed traces, not a reason every extremizer can be compressed into that form.

The general missing step is a support-uniform t-star allocation for arbitrary t-intersecting traces (or another way to bypass it). An optimal bound on a single full cube does not itself give a shared allocation across supports. The binomial comparison here concerns the standard Frankl templates; no earlier-resolution or priority claim is made.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/2ef5dd846321af34d6dea35b1df98ca51d14a86e/research/borg-higher-intersection-template-allocation.md).
