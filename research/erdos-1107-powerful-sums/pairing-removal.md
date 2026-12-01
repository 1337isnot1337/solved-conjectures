# Removing the pairing terms when the target is the modulus

Use the [prime-fibre notation](kloosterman-fibre.md), with $r\ge3$, $s=r+1$, $d=2r$, $p\nmid 2r(r+1)$ and all $H_i,L_i$ nonzero modulo $p$. Let $M(\mathbf W)$ count perfect matchings of the indices in which partners have equal $W_i=H_i^{r+1}L_i^r$ modulo $p$. Set it to zero for odd $s$. Then

```math
K_p(0;\xi)=p^s M(\mathbf W)+O_r(p^{s-1/2}).
```

This identifies every contribution larger than the square-root bound at prime modulus on this set of frequencies. The matching terms can be removed on the primal side without altering the count in a positive box whose individual summands are below $p/2$.

### The connected group of the family

The sheaf $V=M(1)$ here denotes the weight-zero Tate normalization of the rank-$`d`$ sheaf in the [Kloosterman calculation](kloosterman-fibre.md), whose trace is $(B(t)-1)/p$ on the prime field. At every finite extension its trace is real: simultaneous negation of both summation variables conjugates the additive phase, since $2r+1$ is odd. Purity and equality of all closed-point traces with those of its dual give arithmetic self-duality. The sheaf is geometrically irreducible.

Over a splitting field the character tuple is $T=\mu_a\cup\mu_b$ in the multiplicative character group, where $a=r+1$, $b=r$ and the trivial character occurs once. Its translation stabilizer is trivial. Indeed a stabilizing character must belong to the union, and any nontrivial member of one subgroup takes a nontrivial member of the other outside the union because their orders are coprime. This excludes Kummer induction. Inversion preserves the tuple; the product of the tuple is the quadratic character, since exactly one of $a,b$ is even. In the terminology of Katz's classification the self-duality is symmetric. For $p>2d+1$ the connected geometric monodromy is $`\mathop{\mathrm{SO}}_d`$. The arithmetic self-duality is consequently symmetric as well. [Kowalski–Michel–Sawin, Definition 2.1 and Theorem 6.2 (Katz)](https://people.math.ethz.ch/~kowalski/kloosterman-characters.pdf)

For the distinct dilates $V(t/W)$ the connected geometric monodromy is the full product of these special orthogonal groups, with finitely many possible primes excluded in terms of $r$. Here are the details of the independence argument. A Lie subalgebra projecting onto each of several simple Lie algebras has zero solvable radical. Each simple ideal of that subalgebra projects either to zero or isomorphically to a factor. If the product is not full, the projections onto two factors therefore form the graph of an isomorphism. The full geometric monodromy preserves the Lie algebra of its connected component. Conjugating that graph would identify the adjoint representations of these two dilates. The orthogonal Lie algebra is simple for our $d\ge6$ and its adjoint representation is $\bigwedge^2 V$. This test also treats the outer automorphisms at rank eight.

On the tame cover from the Kloosterman calculation the wild characters of the exterior square at zero are indexed by $d(cW)^{1/d}(\zeta_i+\zeta_j)$ for $i<j$, where the $\zeta_i$ are all the $`d`$th roots of unity and $c=-1/(a^a b^b)$. Distinct scalars give distinct Artin–Schreier characters on wild inertia since their difference has a simple pole. In the prime field,

```math
\sum_{i\lt j}(\zeta_i+\zeta_j)^d=d^2-d2^{d-1}.
```

Indeed the sum over ordered pairs has only its two endpoint binomial terms left; remove the diagonal and halve. The displayed integer is nonzero. Outside the primes dividing it, equality of the two multisets of wild characters would give equality of $W$ by taking this moment. This rules out the graph for distinct dilates. The finitely many excluded primes can be absorbed in all the stated $O_r$ estimates using the trivial bounds there.

### Counting invariants

Group the $s$ tensor factors by their value of $W$. In each group the tensor degree is at most $s<d$. In that range the orthogonal invariant tensors are the pair contractions, linearly independent for distinct matchings. To pass from the orthogonal group to its connected subgroup, a generic tuple of fewer than $d$ vectors spans a proper nondegenerate subspace, whose orthogonal complement admits a reflection fixing the tuple. Hence their invariant multilinear polynomials agree. The first fundamental theorem for the orthogonal group gives the contractions; their independence follows by assigning different orthonormal basis vectors to the different pairs of one prescribed matching. Every such tensor is fixed by arithmetic Frobenius, by the arithmetic self-duality for identical $W$. Thus there are precisely $M(\mathbf W)$ invariants (and the same number of coinvariants) in the normalized tensor. [Weyl's invariant theorem, Lehrer–Zhang, Theorem 3.1](https://arxiv.org/abs/1102.3221)

The compactly supported degree-two trace on the multiplier line contributes $pM(\mathbf W)$; the degree-one trace is $O_r(\sqrt p)$ by the conductor and weight calculation for the prime fibre. Multiplying by $p^s$ for the removed Tate twists and dividing by $p$ for orthogonality gives the theorem. The constant terms in $B$ cost $O_r(p^{s-1})$, and the multiplier-zero term costs $1/p$.

### An exact subtraction for a positive box

Write $w_i=u_i^a v_i^b$. For a specified pair the complete transform of $w_i+w_j=0$ has the elementary value

```math
C_{ij}=p^2 1_{W_i=W_j}-p(N_H+N_L)+(p-1),\qquad N_H\le b,\quad N_L\le a .
```

To see this, the ratios $h=u_j/u_i$, $k=v_j/v_i$ satisfy $h^a k^b=-1$. Fix one such pair. All others are obtained by multiplying its coordinates by $(t^b,t^{-a})$, once per unit $t$. Summing over $u_i,v_i$ gives a product of two Ramanujan sums. $N_H$ counts the ratios with $H_i+hH_j=0$ and $N_L$ those with $L_i+kL_j=0$. Both vanishings occur together for exactly one ratio pair if $W_i=W_j$ and for none otherwise, since $a+b$ is odd.

On the primal torus subtract from $1_{F=0}$, for every perfect matching, the product of the partner indicators $1_{w_i+w_j=0}$. Its transform is $K_p-\sum_\pi\prod_{ij\in\pi}C_{ij}$, of size $O_r(p^{s-1/2})$ at all the stated frequencies: each product has leading term $p^s$ precisely for a matching counted by $M(\mathbf W)$. In a positive integer box where every $w_i<p/2$, every subtracted partner indicator vanishes. In particular one can choose the $w_i$ close to $p/s$ and require $0<F<2p$; in this range the modified indicator still detects exactly $F=p$. The remaining incomplete sum of the square-root-sized transform in that particular box is open.

### Zero residues in translated boxes

The [translated-box estimate](kloosterman-fibre.md) holds also at $n=0$ at the integer factor length. More precisely, if $2\le H\le p^{1/4}$, its mean square error against $U(y)/p$ is $O_r(H^m/p)$ uniformly in every residue, including zero. For $H\asymp p^{1/(2r+1)}$ the proportion of empty translates is consequently $O_r(p^{-1/(2r+1)})$ at zero as well.

To prove the new case, let $P(h)=|\widehat{1_{[1,H]}}(h)|^2/(pH)$. It is a probability on the frequency field, $P(0)=H/p$, and its additive Fourier transform is the nonnegative normalized difference histogram of the interval, with sum $H$. For independent coordinates with this law, the probability of any prescribed nonzero $W=H_i^aL_i^b$ is $O_r(1/p+H^2/p^{3/2})$. Indeed the equation is parametrized on the torus as $(h_0 t^b,k_0 t^{-a})$. Completion against the two copies of $P$ gives the zero frequency $(p-1)/p^2$. At any other frequency the rational-function Weil bound for this parametrization is $O_r(\sqrt p)$: any nonzero coefficient gives a pole of order $a$ or $b$ prime to $p$. Sum the nonnegative transform weights to obtain the stated error. Thus for the stated $H$ the prescribed-value probability is $O_r(1/p)$.

Call a row active if both dual coordinates are nonzero. For a fixed pattern with active rows, its centered transform is $O_r(p^{s-1/2})$ unless every active $W$ occurs evenly often. Indeed the other rows are bounded sums of Kummer characters with coefficients $O_r(p)$ as in the [prime calculation](kloosterman-fibre.md). Their finite geometric monodromy leaves the connected product of special orthogonal groups unchanged. If a value occurs oddly often, its connected factor has no invariants; the same trace bound applies. Terms omitting a weight-two active factor cost $O_r(p^{s-1})$. For a pattern with at least one active row to be exceptional there must therefore be a pair of equal nonzero $W$. Such a pair has probability $O_r(1/p)$ by fixing one row and bounding the probability for the other. The event that every row is inactive has probability at most $(2H/p)^s=O_r(1/p)$. The unconditional bound on the centered transform is $O_r(p^s)$ throughout, from the individual pair sums. Its squared average against the product law is now $O_r(p^{2s-1})$, giving the claimed result by Parseval. For the finitely many excluded primes the constants may again be enlarged.

The translation qualification is necessary even at this scale. If $H=\lfloor c p^{1/(2r+1)}\rfloor$ with $s c^{2r+1}<1$, then every point of $[1,H]^m$ has $0<F<p$. This particular translate misses zero for every sufficiently large prime while almost all translates meet it. For representing $p$, comparable summand sizes must also allow the real sum to reach $p$.
