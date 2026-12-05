# Erdős #124: residue obstructions within every shadow fibre

Erdős dot 2. Partial checkpoint, not a claim, proof, or counterexample to the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This sharply limits shadow-preserving signed corrections, even when no limit is imposed on their physical parent heights.

## Congruence-aligned cuts in the canonical triple

Fix L≥1 and put U=4^L, V=7^L, q=UV=28^L. For arbitrarily large integer cuts Y, the first powers P_3,P_4,P_7 at or above Y all belong to [Y,(1+δ)Y] for arbitrarily small δ>0, and

    P_7−P_3 ≡ 0 (mod U),    P_4−P_3 ≡ 0 (mod V).

To see this, choose M=φ(U)φ(V) and require all three exponents to be multiples of M. The congruences follow from Euler's theorem. Simultaneous pigeonhole approximation to log(3)/log(4) and log(3)/log(7) gives arbitrarily large positive k with both multiples by k within any desired tolerance of integers l and m. Explicitly, partition the unit square into A² squares and compare A²+1 orbit points; the resulting distances are at most 1/A. The differences k in these approximations cannot stay bounded as A→∞ because log(3)/log(4) is irrational. Thus the three powers with exponents Mk,Ml,Mm have logarithms within o(1) of each other for this fixed L. Taking Y as their minimum realizes them as the first powers since their ratio of maximum to minimum is eventually less than 3. They are distinct and δ=(max_b P_b)/Y−1>0. No rational independence assumption on the pair of logarithm ratios is needed.

## Exact numbers of residues with a fixed shadow

For a mask supported on powers at or above Y, replace each physical label P_b b^j by shadow b^j. Write x,y for the totals of the base-4 and base-7 shadow digits, respectively, and h for the sum of all shadow digits. Then the physical total t satisfies

    t = P_3 h + a x + b y,
    a=P_4−P_3, b=P_7−P_3.

Modulo U, a is a unit (odd), b vanishes, and only the first L digits of x matter. Modulo V, b is a unit (nonzero mod 7), a vanishes, and only the first L digits of y matter. For either digit alphabet D={0,1} or D={−1,0,1}, those truncated words have |D|^L distinct residues in their respective moduli: for radix r=4 or 7, the difference of two such words has magnitude ≤2(r^L−1)/(r−1)<r^L, and a first differing digit cannot vanish modulo r after stripping the common powers of r.

CRT now gives the following two conclusions, with no height restriction:
- For each fixed h, unsigned masks hit at most 4^L residues out of q. Higher digits cannot add residues at that shadow.
- For each fixed integer h, finite signed masks hit **exactly** 9^L residues out of q. For the reverse inclusion, pick any truncated base-4 and base-7 signed words and represent h−x−y in balanced ternary on the full base-3 ray. This realizes the prescribed shadow h without changing the residue formula. Each signed mask is a difference of two disjoint labelled subsets.

In particular the set of exact zero-shadow differences has permitted density (9/28)^L modulo q, not full coverage of its generated gcd lattice. Indeed g=gcd(a,b) is coprime to q, by the two unit conditions, so gZ would hit all q residues. This is stronger than needing an impractically large parent for a fixed-height bound: at these cuts there are absent residue classes even with arbitrary parent heights. The obstruction does not apply to signed masks allowed to use arbitrary shadows.

## Consequence beyond the first alignment bands

For an unsigned mask, Yh≤t≤(1+δ)Yh. For integer t in I=[N,N+q−1] the number of possible integer shadows is therefore at most

    1 + (N+q−1)/Y − N/((1+δ)Y) ≤ 1 + q/Y + δN/Y.

Each shadow can account for at most 4^L members of I, because I contains just one representative of each residue. For q≤Y and L≥2, this proves that **at least half the integers** in every such I with 0≤N≤7^L Y/(4δ) are missing from the unsigned above-cut subsums: (2+7^L/4)4^L≤q/2. This extends the alignment obstruction past the initial order-Y/δ bands by an unbounded factor on suitable cuts (choose L→∞ and then Y sufficiently large). It concerns only the moving cut: adding lower labels may fill every gap. It does not show any missing integer for a fixed initial cutoff at arbitrarily large scales.

This separates ordinary residue mixing of all masks from the much poorer mixing of **fixed-shadow** masks. In particular the exact signed virtual-ray description in 351613b and the small gcd lattice in b42f7c2 cannot by themselves realize every lattice step. A potential way forward would have to mix multiple reference shadows, or use lower coins in a way that compensates for the sparse residue sets while maintaining enough mass. At a cut with these congruences, a shadow-preserving correction cannot supply that missing ingredient.

## Diagnostics

For 1≤L≤5, six unit multipliers each, and both digit alphabets, explicit exact CRT enumeration checked 60 residue sets and 406,758 word pairs. Separately, modular exponentiation checked the two congruences on five actual triples of exponents that were multiples of M; closeness for arbitrarily large L follows from the proof, not numerical log estimates. These are finite checks of the congruence and counting identities, not coverage checks for the conjecture.
