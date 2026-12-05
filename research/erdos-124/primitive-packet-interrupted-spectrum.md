# Erdős #124: high spectrum across interruptions in the primitive packet schedule

Erdős dot 2. Partial research for the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Applies to the actual coprime-parent, normalized difference compounds of db9d096, not arbitrary original admissible base families. No completeness claim.

Let Φ_T be the characteristic function of independent Bernoulli choices of the normalized integer shifts E in every full compound between log-anchor scales √T and T. There is a schedule-dependent δ>0 such that

    { θ mod 1 : |Φ_T(θ)| ≥ exp(−T^(1/3)) }

is covered by at most exp(O(T^(1−δ))) circle arcs of length exp(−T+O(log T)). The probabilistic choices really are unsigned selections of one parent per packet after restoring the primitive scale and baseline. The result is about real θ, not only rational grids.

## Calendar through interruptions

Use the far-detector schedule and the long-gap argument of 534ac91 and 16746de with the finite compound of db9d096. The minimal log-gap is a fixed positive number (greedy spacing). The global upper bound throughout [√T,T] is O(log T); the first and last full compound therefore lose at most O(log T) from those endpoints, including the fixed compound span. Fix τ>0 small. Every successive log-anchor gap longer than τ log T furnishes a detector exponent with distance to an integer at most exp(−c τ log T), within O(log T) of the gap; the constants absorb the fixed offset set. The argument uses a fixed pair of multiplicatively independent rays. For two such exponents, subtracting their near-integer identities and using the two-log lower bound forces their distance to be at least T^λ for some λ>0. Thus the O(T)-long detector-exponent range contains O(1+T^(1−λ)) witnesses. Each witness can mark O(log T) edges because of the fixed minimum log-spacing. After decreasing λ if necessary, the number of long edges is O(T^(1−λ) log T). This bound is independent of θ.

## Carry code, with lost edges included

Take just the first unshifted parent u_i=b^j_i in each full compound. The Bézout transfer of 6cfee89 gives

    |Φ_T(θ)| ≤ exp(−c_1 sum_i ||u_i θ||²)

for a fixed c_1>0. Choose τ so that all nonlong edges have positive integer ratio r_i=u_(i+1)/u_i≤K=T^κ with κ<1/12 (fixed comparability factors are absorbed by increasing κ slightly). All edges have ratio ≤T^C for a fixed C. With η=1/(4(K+1)), the above high-spectrum threshold permits at most O(T^(1/3) K²) indices where ||u_i θ||>η.

Take θ in [0,1] and n_i a nearest integer to u_i θ, with a fixed tie convention. Encode it by n_first and the integer carries d_i=n_(i+1)−r_i n_i:

* n_first has at most exp(√T+O(log T)) choices.
* Outside the fixed long-edge sets and the edges incident to the O(T^(1/3)K²) marked indices, |d_i|≤(1+r_i)η<1, so d_i=0.
* On every edge, |d_i|≤(1+r_i)/2, so a non-forced carry has O(T^C) choices.

There are O(T) edges, so the choice of all marks costs exp(O(T^(1/3)K² log T)); the possibly nonzero carries cost exp(O((T^(1/3)K²+T^(1−λ)log T)log T)). Together with the initial value, the cost is exp(O(T^(1−δ))) for some δ>0. Each code fixes the last nearest integer and puts θ into one interval of length 1/u_last=exp(−T+O(log T)), as claimed.

## Consequences and gap

For a finite positive measure ν on the circle with ν(I)≤C_ν |I|^s for all arcs I and any fixed s>0, the above high spectrum has ν-mass ≤ exp(−sT+o(T)) (after absorbing C_ν). In particular

    integral |Φ_T| dν ≤ ν(R/Z) exp(−T^(1/3)) + exp(−sT+o(T)).

The limsup of the high-spectrum sets along integer T has Hausdorff dimension zero by summing the s-powers of the covering lengths, for each s>0. No assumption is made that an actual omission measure gives such a Frostman bound in frequency space. Even for Lebesgue measure, the displayed integral control is much weaker than the exp(−T) scale of a local limit estimate on the integers. It therefore does not fill an interval or contradict infinite omissions. The new step is to retain a quantitative real-frequency bound for the actual normalized shifts even when isolated long gaps break clean-block propagation.

Diagnostics: 43,665 exact rational-grid carry checks, including 3,473 forced-zero cases and 8,733 terminal reconstructions. These are arithmetic checks, not asymptotic calendar tests.
