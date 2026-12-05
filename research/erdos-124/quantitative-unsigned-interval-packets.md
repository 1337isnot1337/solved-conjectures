# Erdős #124: quantitative consecutive intervals from bounded-gap helpers

Erdős dot 2. Partial progress for the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This makes the actual unsigned interval construction of ed1b66f quantitative in the full-ray case and with bounded-gap helper indices. It does not claim completeness below the earlier mass criterion.

## 1. Uniform residue mixing with nonconstant exponent gaps

Take finitely many helper bases b. On each ray use an increasing sequence of selected exponent indices, with all successive gaps at most a fixed B. For a modulus q, assume that every prime divisor of q is avoided by at least one helper base (no single ray has to be a unit modulo q). Put ell=1+ceil(log_2 q), m=number of helpers, K=max_b b^B and rho=1−1/(2K²).

Any independent Bernoulli choice from L consecutive blocks of ell selected labels **on each helper**, starting at arbitrary selected indices, gives relative residue error at most

    2^m ((1+2K rho^L)^(m ell)−1).

This extends 8d85b9d to irregular exponent gaps. In one block, on a ray b, the character phases obey x_(j+1)=r_j x_j modulo one with r_j=b^(gap_j) between 2 and K. Call a position bad if the distance to an integer is at least 1/(2K). At good positions, signed nearest representatives propagate by exact multiplication up to the next position, so each consecutive good run has constant sign (zero can be counted with nonnegative sign). The mixed-radix digits floor(r_j x_j), using x_j in [0,1), are then all the lower extreme 0 or all the upper extreme r_j−1 on a good run. Given k bad positions there are at most 2(2K)^k binomial(ell,k) words. The mixed-radix cylinder of ell specified digits has length 1/product_j r_j <1/q; hence each word identifies at most one q-grid starting point.

Assign each prime power of q to a helper prime to it; the tuple of starting phases determines the original character by CRT. With no bad positions any nonzero starting distance would grow by at least 2^(ell−1) from at least 1/q, which is impossible. Thus only the trivial character has zero bad positions in all rays. The count for k total bad positions is at most 2^m (2K)^k binomial(m ell,k). Each bad position incurs an absolute cosine factor at most rho. Applying Hölder to the block products as in 8d85b9d, summing the resulting binomial bound and using Fourier inversion gives the claimed relative error. Choose L=O_(m,K)(log(ell+1)) for error <1, which proves exact residue coverage using O(log q log log(q+2)) selected positions per ray. Since the exponent gaps are bounded, the same order of exponent span suffices.

## 2. Height bound for actual interval packets

Let A be a primitive-class anchor of mass ≥1/2 as in ed1b66f, root a and finite exponent period P, and assume the chosen helpers have the preceding bounded gap property and avoid all primes of a between them. For Y sufficiently large, any nonzero signed target t with |t|≤Y can be realized on labels all at least Y and of maximum physical value at most

    exp(C log Y log(log Y+2)).

Indeed choose a^J=q≥Y with J a multiple of P and q≤a^P Y, passing any fixed starting cutoff when Y is large. Use the residue lemma on each helper starting at its first selected label ≥Y; this starts within O(1) in log size of Y. The logarithmic span is O(log Y log(log Y+2)), so a residue representative c is a sum of positive labels bounded in total by exp(C log Y log(log Y+2)). A geometric sum over each fixed ray bounds the total by a constant times the largest permitted helper power. Correct the remaining t−c in the signed anchor system normalized by q. Stop its prefix as soon as its unsigned mass reaches |t−c|/q. The largest normalized label used is at most 2|t−c|/q+1 by the signed prefix criterion. Scaling back shows the anchor part has the same height bound. The helper and anchor labels are disjoint.

For a fixed initial cutoff, construct disjoint trade packets of differences 1,2,4,...,2^(k−1) as in ed1b66f. Choose the next log-height threshold deterministically by T_(j+1)=C' T_j log(T_j+2) with a sufficiently large constant and initial T_0. Each packet at step j can use labels in [exp(T_j), exp(T_(j+1))) and the prescribed difference 2^j never exceeds exp(T_j). Taking the two mask choices per packet gives an unsigned interval of length 2^k. The total of all eligible labels below exp(T_k) is O_D(exp(T_k)), so the interval fits below that bound.

Writing u_j=log T_j, one has u_(j+1)−u_j=log u_j+O(1), hence u_j=(1+o(1)) j log j. Indeed u_j initially grows at least linearly; the recurrence and induction bound it above by O(j log(j+2)); then log u_j=log j+O(log log(j+2)) and summation gives the asymptotic. Consequently, for every sufficiently large X, there is an actual consecutive interval of unsigned sums inside [0,X] of length at least

    exp((log 2−o(1)) log log X / log log log X).

All labels may be taken past any fixed lower bound. This holds even for the subcritical pair {3,7}, whose subset sums have zero asymptotic density by the elementary digit count. The result also applies to the strict-mass safe calendars used in ae2cf91, for which helper exponent gaps are bounded: choose safe sites from the fixed open recurrence chart with a fixed ratio spacing, cycling across helpers. It does not apply unchanged to the critical calendars with logarithmic, unbounded gaps.

For perspective, on a two-class family the class-product obstruction of c129771 implies a lower bound Y^(2−o(1)) on the largest label of an exact unit trade above Y. A single nonzero class cannot supply a unit, and if two classes contribute then their smaller absolute total must be ≥Y^(2−o(1)); a fixed-ray geometric bound converts that into the label-height statement. Thus a near-linear packet height cannot be attained by this formulation. The upper and lower height bounds still have a logarithmic exponent factor between them, and the existence of long intervals alone does not give coverage outside the disjoint bounded-gap-complement criterion.

Diagnostics: checked 1,900 mixed block histograms and 181,601 distinct mixed-radix cylinders, including composite cases with no globally invertible base. This tests the coding step only; the recurrence and Fourier arguments give the general bounds.
