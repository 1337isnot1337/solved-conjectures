# Kelly–Ulam: the quadratic smaller-deck rate and the tableau edge

**2026-12-18, #1643. Research only.** For the [unblown consecutive-load selector pairs](UNBLOWN-SELECTOR-CORE-CARDS.md), the full exact-formula range admits an asymptotic with a Tracy–Widom factor. This concerns the ordinary decks of this family, not general reconstruction or the optimum over graph pairs.

Choose t≡0 mod 4 as in the all-orders construction, put h=t/2, and use its bare order b and parent order n. Define

    α = t² b/n,    ρ = r/t²,    x = (t−2√r)/r^(1/6).

Let I_r be the involution count, and F₁ the GOE Tracy–Widom distribution function in [Baik–Rains, Theorem 3.4, equation (3.20)](https://arxiv.org/pdf/math/9905084v4#page=16). Uniformly for 1≤r≤h²+h as n→∞,

    D_r / binom(n,r)
      = (I_r/t^r) · (exp[α(√ρ−ρ)] F₁(x) + o(1)).

At any fixed subcritical fraction ρ→ρ₀<1/4, the F₁ factor tends to one. At r=h²+O(t) within the range it tends to F₁(0). More generally, if r=h²−s t^(4/3)+o(t^(4/3)) with fixed s≥0 and r in range, then x→2^(4/3)s. The bounded factor α can vary with the integer cutoff for t; no limit for α is assumed. The prior small-r error estimate remains sharper where it applies.

## 1. Impose the tableau row cutoff

Let I_(d,t) be the sum of f^λ over standard tableau shapes of size d with at most t rows, with I_(0,t)=1. In the no-port reflection/convolution proof, the only change for d>t is to keep this row restriction. All partitions counted there have row sizes at most d≤r and the smallest initial load m exceeds r for large n, so the nonnegative-load boundary adds no further restriction. Each falling factor lies in [m−r,m+t], with at most r factors. Since r=O(t²) and m grows exponentially, uniformly for d≤r,

    F_d = (m^d/d!) I_(d,t) · (1+o(1)).

Set B=b−t+q. The no-port contribution is still the convolution with binom(B,c), proved by summing over nonport deletions in the [involution note](SMALLER-DECK-INVOLUTION-RATE.md). Let p_(d,t)=I_(d,t)/I_d. After dividing the convolution by m^r I_r/r!, it equals, up to a uniform multiplicative 1+o(1),

    ∑_(c=0)^r binom(B,c) (r)_c/m^c · (I_(r−c)/I_r) · p_(r−c,t).

Under Robinson–Schensted, uniform involutions give tableau shapes with weights f^λ/I_d. Transposing tableaux preserves those weights and exchanges row count with the first row length. Hence p_(d,t) is the longest increasing subsequence CDF at t for a uniform involution on d letters. Baik–Rains (3.20) gives convergence of the centered scaled law to F₁. Since the limit CDF is continuous, convergence is uniform in its argument. Thus as d→∞, p_(d,t) differs from F₁((t−2√d)/d^(1/6)) by o(1), uniformly in t.

## 2. Sum the nonport corrections

Put z=√r B/m, bounded in the entire range. By the [involution ratio estimates](STAR-COLUMN-OVERLAP-BOUND.md#3-uniform-asymptotic-through-rt), the c-term above is bounded by z^c/c!, including when it is taken to be zero for c>r. Thus tails in c are uniformly small by making a fixed cutoff large. Along any sequence with r→∞, for each fixed c, the term before p_(r−c,t) equals z^c/c! times 1+o(1). Here B→∞ and each of the c factors in (r)_c·I_(r−c)/I_r is asymptotic to √r. Furthermore p_(r−c,t)=F₁(x)+o(1) along such sequences. To check the moving argument, if t/√r is bounded, the scaled arguments at r and r−c differ by o(1); F₁ is uniformly continuous. If t/√r tends to infinity, both arguments tend to +∞. These two checks imply the statement for arbitrary sequences by subsequences.

Along sequences with r bounded, z→0 and all nonzero limiting weight is at c=0, where p_(r,t)=1 and F₁(x)→1. Truncating by the common factorial bound and using the two cases proves that the normalized no-port convolution is exp(z)F₁(x)+o(1) uniformly. This is an additive error at this normalization, not a claim about the far left tail of F₁.

## 3. Restore the common normalization

Since mt=n−b−q−binom(t,2), q<t, and b=O(n/t²),

    r log(mt/n) = −αρ+o(1),    √r B/m = α√ρ+o(1)

uniformly. Also binom(n,r) is n^r/r! times 1+o(1). The one-missing-port deficit is at most t D_(r−1)^(0) by the [star-column expansion](STAR-COLUMN-OVERLAP-BOUND.md). Using the same uniform factorial majorant at r−1, its contribution after division by m^r I_r/r! is O(t r/(m R_r))=O(t√r/m)=o(1), with R_r=I_r/I_(r−1). All other port-omission buckets have zero deficit. This proves the claimed expression after changing from m to n/t.

## Attribution and audit

[Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the earlier parity mechanism for one-deletion overlap in a separate extremal question. The signed walk count uses [Gessel–Zeilberger](https://doi.org/10.1090/S0002-9939-1992-1092920-8); the limiting CDF is entirely due to Baik and Rains, and is imported for *unconditioned* involutions, not fixed-point-free ones or uniform permutations. [Groenland et al.](https://arxiv.org/abs/2103.13359) give context for smaller-deck reconstruction. A targeted current-source check did not locate this selector formula in prior literature or an accepted general resolution; priority is unclaimed. Written self-audit checked row-versus-column symmetry, the optional core/leaf correction at quadratic r, and uniform tail domination. No independent review, formal verification or publication on main.
