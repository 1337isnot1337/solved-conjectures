# Erdős #124: linear modular correction for primitive anchors and shifts ±2

Erdős dot 2. Partial result on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Generalizes a34bdf8 to signed primitive-class anchors as in ed1b66f, and includes shifts ±2 without a third large block. No ordinary-space interval or completeness is asserted from this modular seed.

Let D be admissible. Suppose it contains a subfamily A={a^e:e∈E} of one primitive root a, with reciprocal mass σ_A≥1/2. Put L=lcm(E). Then for every fixed original cutoff, the moduli

    q=a^K−c,     K≡0 mod L,    c∈{−2,−1,1,2},

have unsigned correction sets of weight O_D,s(q), ignoring q≤1. The same estimate holds for divisors with fixed bounded cofactor. For example, it applies at 3^K±2 whenever 3∈D, and to admissible dyadic-anchor families without the base 2. By 58e6254, omission progressions of all the indicated steps have bounded length independent of K. No assumption of unit a modulo q is needed.

## A finite doubled signed template

Take m=a^J beyond the original cutoffs on A with J a multiple of L. Use fixed helpers H from D outside A whose unsigned sums hit every class mod m. For each prime dividing a, gcd(D)=1 provides a base not divisible by that prime, outside A. On the chosen rays take enough distinct powers of fixed recurring residues modulo m. Their residues together generate the full cyclic group; reducing coefficients modulo m realizes all classes with finitely many labels, as in ed1b66f. Let V=sum H. Start each nonanchor ray beyond H and the exponent cutoff, and let C denote the sum of its start labels weighted by reciprocal weights.

Choose Y=m a^(jL) for a sufficiently large **fixed** j. Let B be the finite set of anchor labels in [m,Y). It has sum S=σ_A(Y−m) by aligned endpoints. Its signed sums give exactly all m-multiples between −S and S. Indeed after normalizing by m the system starts each ray at exponent zero. For any coin x≥2 its preceding mass is at least σ_A(x−1)≥(x−1)/2, so the three signed copies of the covered interval overlap or abut at every extension, including the initial unit labels.

For each x in B use both the actual label x and its shifted label a^K x on the same ray (shift that base's exponent by K/e). For sufficiently large K the shifts are disjoint and lie above q. Their residue choices are x times {0,1,c,c+1}. If c is 1 or 2 these coefficients contain {0,1,2}, which gives a translate of the entire signed template; for c=−1 or −2 they contain {−1,0,1}, giving the template itself. Thus modulo q the allowed sums cover the image of an m-step interval with endpoint difference 2S. Adding H covers the image of a consecutive integer interval of endpoint difference 2S−V, by selecting the helper sum matching each residue mod m. This works in ordinary integer coordinates before projecting mod q; it does not require gcd(m,q)=1.

## Growing it requires only mass one in total

The still-available high rays start at Y on A and the fixed allowed starts on all other bases. Their cutoff cost is σ_A Y+C. Choose Y large enough that 2σ_A(Y−m)−V≥σ_A Y+C. At any cut x their prefix sum is ≥x−(σ_A Y+C), by admissible mass. As in a34bdf8, append each high label <q to the consecutive integer interval **inside the residue image**, using overlap of the interval and its translate, until the covered interval has endpoint difference at least q. The large shifted block is disjoint from this append step and costs a^K S=O_D,s(q), with S fixed. The high-label mass is O_D(q); the initial template and helpers are fixed. Bounded cofactors follow by projection, and finitely many small moduli may be absorbed by 8d85b9d. The shifts can still differ from their residue representatives by multiples of q, which is the essential remaining ordinary-space gap.

Exact diagnostics covered 10 mixed {3,4,7} windows at 3^k±2 with 3,567,003 modular state updates. A separate test of the genuine dyadic anchor {4,8,16}, mass 19/35, checked 39 prefix extensions at normalization levels aligned modulo 12.
