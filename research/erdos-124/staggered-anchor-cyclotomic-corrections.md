# Erdős #124: staggered anchors for linear cyclotomic corrections

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). An exponent shift need not duplicate a given physical anchor ray. Two interleaved residue templates can fill the lattice even if the anchor's reciprocal mass is well below one third.

**Proposition.** Let D be a finite base set of gcd 1 and reciprocal mass ≥1, s a fixed positive cutoff, and A={a^e:e∈E}⊆D for a fixed integer a≥2. Write L=lcm(E) and choose phases t,k modulo L. On the radix ladder j=0,…,L−1 put

    n_j = #{e∈E : e divides t+j} + #{e∈E : e divides t+k+j},
    F=a^L,   B=sum_j n_j a^j.

Suppose B≥F−1, and whenever n_j>0 we have a^j≤1+sum_(i<j) n_i a^i. Then for each positive q=a^K±1 with K≡k mod L there are actual unsigned correction labels of total weight O_D,s(q) hitting all residues mod q. In particular omitted progressions of such steps have bounded length uniformly in K, by 58e6254.

## Why the staggering works

Choose M≡t mod L large enough that m=a^M≥2 and M>max_e e(s−1). On the nonanchor rays choose fixed helpers H covering mod m, of total weight V; a unit ray at each prime dividing a supplies a repeated residue unit at that prime, and enough distinct copies of those residues give the whole additive group mod m. Denote the weighted sum of the new nonanchor starts above H by C.

Take Y=a^(M+rL) for some fixed positive integer r. Use the unshifted anchor labels in [m,Y) and a second block of actual anchor labels in [m a^K,Y a^K). For each j≥0 with m a^j<Y, the two sets of physical labels have multiplicities given by the two summands of n_(j mod L). The upper contributes the residue ±m a^j, with the sign dictated by a^K≡±1 mod q. When the sign is negative, complement the choices in the upper block; this translates the entire virtual positive subset-sum set, with no change to its interval length.

In units of m, one period covers [0,B] by the usual predecessor-size criterion. The next period is a dilated copy by F. Since B≥F−1, adding this whole period covers an interval [0,B(1+F)]; the induction works at every boundary because B(1+…+F^(r−1))≥F^r−1. Thus the seed covers a step-m interval in residue coordinates of endpoint difference S_low+S_upper, where S_low is the total of the actual unshifted anchor block and S_upper is the normalized-down weight of the upper block. Adding H gives an interval of residue images with endpoint difference W=S_low+S_upper−V.

For a cutoff z let C_A(z)=sum_(b∈A) p_b(z)/(b−1), where p_b(z) is the first power on its ray at least z. Then S_low=C_A(Y)−C_A(m) exactly, whether or not m or Y is simultaneous across the rays. The virtual upper weight S_upper tends to infinity as r increases because each period has upper labels. Hence fix r with S_upper≥C_A(m)+C+V, so W≥C_A(Y)+C.

Now adjoin actual powers below q, with anchors restarted at Y and other rays at their selected starts. The weight of strict predecessors at each x is ≥x−C_A(Y)−C by full reciprocal mass ≥1, so the interval and its translate by x overlap or abut in the residue image. At q the endpoint difference is at least q. The upper block starts above q for large K, and is disjoint from the unshifted block. All labels are physical, distinct by ray and exponent, and above cutoff; their total is O_D,s(q). The finitely many smaller moduli follow from the repeating-residue argument at their prime factors.

## A lower-mass example

For a=2 and E={3,4,6} take t=0. For k=2 mod 12 the list n_j is [3,1,1,1,3,0,3,1,1,1,3,0] and B=4225. For k=10 mod 12 it is [3,0,3,1,1,1,3,0,3,1,1,1] and B=4615. Both pass all predecessor tests and exceed 4095. Thus any admissible D containing {8,16,64} has linear correction weight at 2^K±1 for K≡2 or 10 mod 12. Its sufficient anchor mass is only 71/315. The exact critical example {5,6,7,8,9,10,16,64} has no 2, 3 or 4, and no primitive class of mass 1/3.

Diagnostic: at that critical example, s=1,2,3 used start phases M=3,8,14 respectively (each passing the same period criterion for both shifts). Took helpers in increasing value order from the nonanchor rays until mod m was covered, and the smallest period multiple satisfying the seed inequality. Verified disjoint labelled masks, minimum cutoff, and full unsigned modular coverage for K=14,22 and both signs by circular bitset shift and union; 12 cases with 1,303,904,256 residue/label positions represented. This is a modular seed with potentially different wraps, not an ordinary-space interval or a resolution of #124.
