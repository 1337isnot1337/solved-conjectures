# Erdős #124: compound packets confine modular mixing failures to a fixed divisor

Erdős dot 2. Partial result on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Extends the actual reserve-difference mixing of 16746de to almost all prime supports, including primes dividing neither parent base. It still does not give consecutive actual sums.

Keep the critical packet scope of c0ea871. Fix two selected classes with representative bases b,c. There is a choice of the reserve schedule and a fixed positive integer Δ, independent of scale and modulus, such that the Bernoulli sum Z_T of the paired shifts e_i=v_i−u_i over log-anchor scale [T,2T] has the following property. If q≤exp(T^α) is prime to gcd(b,c) and g=gcd(q,Δ), then

    max_r |q Pr(Z_T=r mod q)−g Pr(Z_T=r mod g)| ≤ exp(−c_0 T^β)

for fixed constants β>α>0 and sufficiently large T. The second probability uses the same sum and the reduction of r. In particular for coprime parents and q prime to one fixed Δ, it supplies every residue uniformly with stretched-exponential error. More generally it mixes within fibres over g, with no claim to fill fibres of zero mass.

## 1. Reserve packets in pairs with a fixed exponent offset

In the local chart from c0ea871, take a smaller ball by a fixed factor. Let j be the reference ray's exponent and ω its rotation vector. There are arbitrarily large positive h with hω arbitrarily close to zero, by compact orbital recurrence. Choose such a fixed h sufficiently close to zero on the chart scale and large enough that d^h exceeds the fixed required physical ratio. Choose a relative ball Ω' of comparable measure so that both jω and (j+h)ω are in the original chart whenever jω∈Ω'. Since all coordinates stay in the centered chart, the difference between the normalized exponents of b at j and j+h is a fixed integer l, and likewise a fixed integer m for c: write the centered representative of hω and subtract it, with no wrap. They are positive by the physical separation. Put r_*=b^l, s_*=c^m, Δ=|s_*−r_*|>0.

Require both j and j+h to pass the conservative far detector. Each rejects upper density O(1/H), with the same estimate for a fixed shift; choose H large enough that twice this bound is small compared with the measure of the smaller chart, which is still bounded below by a negative power of log H. Then choose h as above. This yields infinitely many successful compound starts. Greedily space successive compound starts beyond the end of the previous compound by the same fixed ratio. Every individual packet satisfies the previous mass-budget proof, including the two packets within a compound because their ratio is sufficiently large. The complement is still syndetic.

The log-gap and deep-witness bounds remain valid for this schedule. In a window of J consecutive reference indices there are ≫J near-chart candidates. For each of the two rejection offsets 0,h, small far-detector offsets (up to a constant times log J) reject O(J/H)+o(J) candidates by discrepancy. The intermediate detector offsets, larger than this and less than a sufficiently small fixed multiple of J, have at most one detecting exponent in the combined interval of length O(J+h), by the two-log separation bound. This exponent rejects at most twice that small multiple of J, plus O(1), accounting for both shifts. Thus a wholly rejected window of length J has a witness at detector offset ≫J, within O(log T)+h of the window at log scale T, by the usual two-log upper bound on possible detector offsets. For J≫log T no such gap is possible; for J=τ log T its witness has exponentially small error in J. The fixed waiting buffer between compounds does not affect either estimate. This is the long-gap argument of 8e70144 and 16746de with two shifts instead of one. Consequently the same clean-window proof applies; choosing window length at least a large fixed multiple of log T also guarantees a whole compound inside every clean window.

## 2. One integer determinant gives a common finite exception

For the two shifts inside a compound write e_0=v−u and e_1=s_*v−r_*u. Then

    e_1−r_*e_0 = (s_*−r_*)v,
    e_1−s_*e_0 = (s_*−r_*)u,

so gcd(e_0,e_1) divides Δ gcd(u,v). If the reduced denominator q' of a rational character is prime to gcd(b,c) and does not divide Δ, the two phases cannot both be integers. This replaces the stronger requirement used in 16746de that **every** phase along the window be noninteger. The recurrence there only needs at least one nonzero residual: if all phase errors were small, they would have the form A v_i−B u_i with at least one coefficient nonzero, and the rational q-grid bound on A or B still contradicts the end-of-window bound. Nonintegrality at one compound pair in each clean window is enough.

Hence the same stretched-exponential bound holds for every character modulo q whose reduced denominator does not divide Δ. The omitted characters are precisely those factoring through reduction modulo g=gcd(q,Δ). Their Fourier projection is the distribution that assigns mass (g/q) Pr(Z_T=r mod g) to each residue r modulo q. The remaining at most q characters have the stretched-exponential bound and are summed as before, proving the displayed estimate.

The finite-bad-divisor conclusion does not require any multiplicative order conjecture or prescribed residues at individual phase returns. It leaves concrete analytic gaps: eliminate or handle the residual distribution on the fixed divisor; then go beyond rational characters to fill an ordinary-space interval. The latter is not implied by exact coverage of all growing finite quotients.

Exact diagnostics: 1,620 compound determinant tests, 558,900 rational character implications (including parents with shared prime support), and 201,960 Fourier projection index checks. These test the arithmetic, not the asymptotic calendar or interval coverage.
