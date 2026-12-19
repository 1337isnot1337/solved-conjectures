# Full local solubility for the signed displacement slices

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). Fix any odd coprime u>v>0. Among positive signed displacements k≤H for f(x)=x⁴+2x and cube gap ratio (u/v)³, the number of slices having integral p-adic points at every prime and ordered positive real points is **Θ_{u,v}(H/(log H)^(1/3))**. In particular the prior cubic sieve has the right order even after imposing the square-scale equation and midpoint integrality locally. This is not a count of integer collisions.

## Exact good-prime test

Use the [signed complement](dot1-quartic-signed-complement.md), with a=u⁸, b=v⁸, D=a−b, S=a+b, Q=a²+ab+b², C=4(u³−v³), R(z)=Qz³−CD² and T=DU−bz. The original equations at k≠0 are equivalent over any characteristic-zero field to

    2D²kB² = G_k(z) = 12zR(z)+6Skz²+k²,
    U = (2R(z)/k+bz)/D,   X=U/u,   Y=(U+z)/v.

In fact the quartic equation gives 2D²B²=k+6z(DU+az); multiplying by T and using kT=2R recovers B²T=N without dividing by T. For integral p-adic points require B,X,Y integral, and at 2 keep X≡Bu³ and Y≡Bv³ mod 2.

Let the finite exceptional set P contain p<17 and all primes dividing uvDQC. At any p outside P:

* If p∤k, use the quadratic character of G_k(z)/(2D²k). This quartic is not a scalar times a square, even over the algebraic closure: its cubic coefficient vanishes and its linear coefficient does not, whereas a square of a quadratic with zero cubic coefficient has zero linear coefficient. The [Weil character sum bound](https://link.springer.com/article/10.1007/s40879-021-00521-5) gives at least p−3√p affine pairs (z,B). At most four have B=0 and p−3√p>4 for p≥17. A point with unit B lifts in B by Hensel, and all reconstruction denominators are units.
* If p|k, necessity is R(z)≡0 mod p. Conversely take such a root z₀. It is a unit, and G'_k(z₀)≡36CD² mod p. Fix B=1 and lift in z. The quartic equation makes 12zR(z) divisible by k in Z_p, so reconstruction is integral. Therefore there is no extra good-prime obstruction beyond the cubic sieve.

## At each exceptional prime some nonzero displacement neighborhood works

The [local scale result](dot1-quartic-local-density.md) gives a fixed positive integral B₀ with original p-adic midpoint solutions at every p for this odd ratio. At an exceptional prime, work with one such solution. If T=0, then R=0, z≠0 and U=bz/D. The fixed-B₀ curve F(U,z)=N−B₀²T=0 is smooth there: if F_U=0 implies B₀²=3Sz²/D², then F_z=3Qz²/D²≠0. The p-adic implicit function theorem gives infinitely many nearby points, whereas the intersection T=0 has at most three, so choose a nearby point with T≠0, preserving integrality and parity. Now the derivative of N−B²T with respect to B is −2B₀T≠0, allowing small changes in z and B with U fixed. Choose z avoiding the finitely many roots of R, so the actual signed k=2R/T and B are both nonzero.

At that point hold z fixed and vary k in a small neighborhood. The derivative in B of 2D²kB²−G_k(z) is nonzero. Reconstruction is continuous in k there, so B,X,Y remain integral with prescribed parity. Choose one such neighborhood at every p∈P, small enough also to prescribe the valuation of k.

## Counting global choices of k with these local properties

Let A be the product of the prescribed prime powers at exceptional primes. Imposing the chosen neighborhoods is accomplished by k=A n with n in one unit class t modulo M supported on P, enlarging M so each prime of P divides M. Away from P, let n range over the monoid of integers supported on primes for which R has a root. The [cubic sieve asymptotic](dot1-quartic-displacement-cubic-sieve.md) gives this monoid size Θ(H/(log H)^(1/3)), since the excluded additional primes in P are finite.

Every unit class modulo M can be attained by a product of at most two primes outside P congruent to 2 mod 3, all of which belong to the monoid. Indeed 3 divides M, so a class congruent to 2 mod 3 is covered by Dirichlet's theorem. A class congruent to 1 mod 3 is the product of two such classes (fix any one prime outside P congruent to 2 mod 3 and divide the desired unit class by it). For each residue class r of monoid elements choose one fixed multiplier d_r in class t/r. Map n↦A d_r n, counting n up to H divided by the largest fixed multiplier A d_r. Each output has at most φ(M) preimages. This proves the same asymptotic order as a lower bound. The upper bound follows from the necessary cubic congruence in the previous checkpoint.

For each positive k, as real z→+∞ take the positive square root B of G_k(z)/(2D²k). We have B of order z² and U of order z³ with positive leading coefficients. Hence both reconstructed intervals have positive endpoints, and the difference of their midpoints is of order z³ with positive coefficient (since u>v), larger than their widths of order z². This supplies the real ordering. Integrality at all finite primes and ordered real solubility, taken separately, do not provide a single integer tuple.
