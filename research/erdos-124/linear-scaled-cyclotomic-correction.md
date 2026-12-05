# Erdős #124: linear correction at 2a^K±1, and cutoff dependence

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Extends bad1c23 to moduli whose seed has to be rescaled by a unit before growing, including 2·3^K±1. No claim of ordinary-space completeness.

Let D, A={a^e:e∈E}, σ_A≥1/2 and L=lcm(E) have the scope of bad1c23, with **odd** a. The actual labelled powers at any fixed cutoff have unsigned correction sets of total weight O_D,s(q) for

    q=2a^K−c,    K≡0 mod L,    c∈{−1,1},

and divisors with bounded cofactor. Therefore the omission progression lengths at these steps are bounded independently of K. This includes admissible families containing 3, and the bound on total weight has optimal linear order.

## Multiply by 2 before making the seed

Use the fixed helpers H and finite anchor template B in [m,Y) from bad1c23. Write V=sum H, S=sum B=σ_A(Y−m), and C for nonanchor weighted start cost after the helpers. Normalize by m only in the *ordinary integer* description of digit choices, not as an invertibility claim modulo q. Multiply all physical residue choices by 2, which is a unit since q is odd. Each pair x,a^Kx for x in B then has residue choices x times {0,2,c,2+c}. These coefficients form four consecutive integers (0 to 3 or −1 to 2). The first three coefficients give the translate of a signed seed as before. The fourth increases the width: all m-multiples in an interval of endpoint difference **3S** are obtained. Indeed after translating coefficients to {0,1,2,3} and normalizing the labels, induction joins four copies at each coin x because the signed-template inequality x≤2S_prev+1 is stronger than x≤3S_prev+1.

Since m is odd, 2 is also invertible modulo m. The residue corrections from 2H leave an interval of endpoint difference W=3σ_A(Y−m)−2V. Select the fixed Y so that W≥2σ_A Y+2C.

Append actual high coins x with 2x<q, using translated intervals in the scaled residue coordinates with shift 2x. Their predecessor weight is at least x−(σ_A Y+C), so W plus twice that weight pays the necessary overlap. At the cut q/2 the interval has endpoint difference at least q. As 2 is invertible mod q, the physical masks hit all residues. The shifted template costs a^K S=O_D,s(q) and does not overlap the append step since its smallest label is ≥m a^K>q/2 for large K. Other costs are bounded by the same geometric estimate as before. Finitely many small q follow from 8d85b9d.

## Quantitative cutoff for the ternary application

For a=3 and σ_A=1/2 achieved by the ternary ray alone, fix one helper base b not divisible by 3. The digit-count mixing proof in 8d85b9d, applied on this unit ray modulo m=3^s (its character starting map is a permutation), gives all unsigned residues with O_D(s log(s+2)) consecutive helper exponents starting at s. Thus V and C are at most exp(O_D(s log(s+2))). The smallest ternary Y satisfying the overlap inequality is also exp(O_D(s log(s+2))). Consequently when K≥C_D s log(s+2) for a sufficiently large fixed C_D, the total correction weight is q exp(O_D(s log(s+2))), using the same bound for whichever earlier construction in a34bdf8 or bad1c23 applies. This is an explicit dependence in the large-modulus range; no uniform cutoff-independent constant has been obtained.

Exact diagnostics: 10 mixed windows for {3,4,7}, cutoffs 1–3 and both signs of 2·3^K±1, totaling 8,944,833 residue-state updates.
