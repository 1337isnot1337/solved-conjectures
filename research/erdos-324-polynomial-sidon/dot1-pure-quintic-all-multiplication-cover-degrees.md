# Exact component degrees at every multiplication level

Partial checkpoint for Erdős #324, issue #1202. This extends the [common mod-2 cover](dot1-pure-quintic-common-halving-cover.md) to every modulus. It clarifies when further quotient sieving can or cannot help. It does not exclude every width ratio or prove Sidon.

Write $`C:qP(X,Z)=P(Y,Z)`$ for the smooth genus-three plane quartic, and $`F_i:C\to E_i`$ for the [three maps to elliptic curves](dot1-pure-quintic-elliptic-quotients.md). Fix a nonempty subset of $`k`$ of them. At level $`N\ge2`$, pull back multiplication by $`N`$ on every selected target, with arbitrary point translations. The geometric numbers of connected components are
```math
 c_1(N)=\gcd(N,2),\quad
 c_2(N)=\gcd(N,2)^3,\quad
 c_3(N)=\gcd(N,2)^4\gcd(N,4).
```
For $`k`$ selected maps, every component has degree $`N^{2k}/c_k(N)`$ over $`C`$ and genus $`1+2N^{2k}/c_k(N)`$.

## Proof

The sign-flip quotients $`\pi_i:C\to H_i`$ have degree two and genus one, with $`\mathop{\mathrm{Jac}}(H_i)=A_i`$. After choosing algebraic-closure base points, the second steps $`H_i\to E_i`$ are degree-two isogenies $`\psi_i`$, up to translation; the formulas $`x=at^2,\ y=atV`$ are generically degree two. Let $`\Pi:J(C)\to A_1\times A_2\times A_3`$ be the product of the norms $`\pi_{i*}`$. Its polarized dual is the sum of the pullbacks. The diagonal compositions $`\pi_{i*}\pi_i^*`$ are multiplication by 2. The off-diagonal compositions vanish: the involution defining $`H_i`$ acts trivially after $`\pi_{i*}`$, and by minus one on $`\pi_j^*(A_j)`$ for $`j\ne i`$. For the latter assertion, the induced nontrivial involution of $`H_j`$ has genus-zero quotient (the full sign quotient is the squared-coordinate conic); its induced action on the elliptic Jacobian is minus one. A homomorphism of abelian varieties annihilated by 2 vanishes. Thus $`\Pi\Pi^\vee=[2]`$ and $`\deg\Pi=8`$. If $`F=(\prod\psi_i)\Pi`$ denotes the induced homomorphism, it has degree 64 and $`FF^\vee=[4]`$.

On integral geometric homology (or the prime-to-characteristic Tate lattices), write $`L_F`$ for the image of $`F`$ in the direct sum of the three target lattices. By [Abel–Jacobi on geometric abelian covers](https://webusers.imj-prg.fr/~laurent.fargues/ICBS.pdf#page=3), the pullback component group is the lattice cokernel modulo $`N`$. The full lattice cokernel has size 64 and exponent dividing 4. At modulus 2 the common double-cover result gives 32 components, so five elementary divisors are even; the only Smith type is $`(1,2,2,2,2,4)`$.

For a pair of targets, project away the omitted lattice $`\Lambda_i=H_1(E_i,\mathbb Z)`$. The intersection $`L_F\cap\Lambda_i=\psi_i[2]H_1(A_i,\mathbb Z)`$ has index 8 in $`\Lambda_i`$. To see equality, the corresponding identity component in the inverse image of $`E_i`$ is $`\pi_i^*(A_i)`$, by the diagonal and off-diagonal identities and the dimension. Moreover $`\pi_i^*`$ is an embedding: a nontrivial kernel element would be 2-torsion by the norm identity, whose connected étale double cover of $`H_i`$ would then be trivialized by $`C`$, forcing the degree-two map $`\pi_i`$ to factor through that étale cover. This contradicts ramification (Riemann–Hurwitz gives four ramification points). The embedded elliptic subtorus has a saturated lattice, giving exactly the stated intersection. The pair cokernel consequently has size $`64/8=8`$; the mod-2 common-cover result gives size 8 there as well, so the pair Smith type is $`(1,2,2,2)`$.

For one target, the norm $`\pi_{i*}`$ is surjective on the lattice, since its polarized dual $`\pi_i^*`$ is an embedding (the norm has connected kernel). The only index is the degree-two isogeny $`\psi_i`$, giving Smith type $`(1,2)`$.

The translated multiplication pullbacks are geometrically unchanged by translation, and all their components have equal degree by the deck translations. They are étale, so Riemann–Hurwitz gives the stated genera.

## Consequences for a finite-field sieve

For a fixed curve, level and tuple, at all sufficiently good reductions of the covers, a tuple survives if and only if Frobenius fixes a geometric component once $`p>4g^2`$, where $`g`$ is the component genus. A fixed component is defined over $`\mathbb F_p`$ and then has a point by Hasse–Weil. In particular, for **odd $`N`$** the cover is geometrically connected for every tuple: beyond that explicit point-count threshold (and outside the finite bad-place set), a good prime cannot reject any tuple at that odd level. For even levels the bound does not bypass the need to understand the component permutation.

Exact sizes for the two-quotient sieve:
| Level | Components | Degree per component | Genus | Sufficient Hasse threshold |
|---:|---:|---:|---:|---:|
| 2 | 8 | 2 | 5 | 100 |
| 3 | 1 | 81 | 163 | 106276 |
| 4 | 8 | 32 | 65 | 16900 |
| 5 | 1 | 625 | 1251 | 6260004 |
| 8 | 8 | 512 | 1025 | 4202500 |

The mod-4 exclusion at 37 in [the 81/41 experiment](dot1-pure-quintic-mod-four-obstruction.md) lies well below the sufficient threshold. The theorem distinguishes small-prime searches at odd levels from the separate Frobenius obstruction at powers of two; neither yields a uniform width exclusion here.
