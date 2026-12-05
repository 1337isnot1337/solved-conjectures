# Erdős #124: linear correction at 2a^K±1, and cutoff dependence

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Extends bad1c23 to moduli whose seed has to be rescaled by a unit before growing, including 2·3^K±1. No claim of ordinary-space completeness.

Let D, A={a^e:e∈E}, σ_A≥1/2 and L=lcm(E) have the scope of bad1c23. The actual labelled powers at any fixed cutoff have unsigned correction sets of total weight O_D,s(q) for

    q=2a^K−c,    K≡0 mod L,    c∈{−1,1},

and divisors with bounded cofactor. Therefore the omission progression lengths at these steps are bounded independently of K. This includes admissible families containing 3 and the dyadic anchors, and the bound on total weight has optimal linear order.

## A scaled seed, including even anchor radices

Use the fixed helpers H and finite anchor template B in [m,Y) from bad1c23, increasing the initial aligned m to at least 4 if needed. Write V=sum H, S=sum B=σ_A(Y−m), and C for nonanchor weighted start cost after the helpers. Set g=gcd(2,m) and u=2/g. Multiplication by u is a unit modulo the odd q, and also a unit modulo m/g. Since 2a^K≡c mod q and every x∈B is divisible by g, the actual pair x,a^Kx has scaled residue choices (x/g) times {0,2,c,2+c}.

These coefficients are four consecutive integers (0 to 3 or −1 to 2). After shifting the coefficient alphabet to {0,1,2,3}, normalize the labels by m as in bad1c23. The first three coefficients give a translate of a signed seed, and including the fourth yields all lattice points on step m/g up to endpoint difference 3S/g: at each coin x the signed-template inequality x≤2S_prev+1 in normalized units is stronger than x≤3S_prev+1. Thus modulo q the scaled seed covers the residue image of such a step progression.

The scaled helpers uH cover all residues modulo m/g because the original H covers mod m and u is a unit modulo m/g. Matching residue classes as before gives a consecutive interval of endpoint difference W=(3S−2V)/g in scaled coordinates. Take fixed Y large enough that W≥u(σ_A Y+C); this follows from 3σ_A(Y−m)−2V≥2σ_A Y+2C.

Append actual high coins x with ux<q, using shift ux in the scaled residue coordinates. Their predecessor weight is ≥x−(σ_A Y+C), so W plus u times that weight pays the necessary overlap. At the cut q/u the interval has endpoint difference at least q. Because u is invertible modulo q, this gives every physical residue. The shifted template costs a^K S=O_D,s(q) and is disjoint from the append step since its smallest label is at least m a^K>q/u for sufficiently large K. Other costs follow from the geometric estimate of bad1c23. Finitely many small moduli may be handled by 8d85b9d.

## Quantitative cutoff for the ternary application

For a=3 and σ_A=1/2 achieved by the ternary ray alone, fix one helper base b not divisible by 3. The digit-count mixing proof in 8d85b9d, applied on this unit ray modulo m=3^s (its character starting map is a permutation), gives all unsigned residues with O_D(s log(s+2)) consecutive helper exponents starting at s. Thus V and C are at most exp(O_D(s log(s+2))). The smallest ternary Y satisfying the overlap inequality is also exp(O_D(s log(s+2))). Consequently when K≥C_D s log(s+2) for a sufficiently large fixed C_D, the total correction weight is q exp(O_D(s log(s+2))), using the same bound for whichever earlier construction in a34bdf8 or bad1c23 applies. This is an explicit dependence in the large-modulus range; no uniform cutoff-independent constant has been obtained.

Exact diagnostics: 10 mixed windows for {3,4,7}, cutoffs 1–3 and both signs of 2·3^K±1, totaling 8,944,833 residue-state updates. An additional 2,880 exact identities verified the scaled pair congruence with odd and even m.
