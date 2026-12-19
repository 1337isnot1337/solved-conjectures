# A possible obstruction for affine additive subspaces

Update, 12 December 2026. The [density gap proof](affine-subspace.md) answers the construction question below and treats integer representatives as well.

Unverified idea for [issue 1122](https://github.com/1337isnot1337/solved-conjectures/issues/1122), 12 December 2026. This concerns one construction for [Erdős 44](https://www.erdosproblems.com/44). It does not settle the unrestricted integer extension question.

Take an additive subgroup $V$ of order $q$ in $\mathbb F_{q^2}$ and $u$ outside it. Let $H$ be the scalar stabilizer field of $V$, of size $s$. Can a multiplicatively Sidon subset of $u+V$ have density tending to one unless $V$ is a line over the field of order $q$?

The suggested route is to count repeated ratios. For distinct $x,y$ in the coset, the solutions of $x'= (x/y)y'$ in the coset are a translate of a vector space over $H$. The ratio repeats precisely when it belongs to the quotient set of nonzero elements of $V$, in which case the multiplicity is at least $s$. The tentative next step is to use a [direction theorem](https://web.mat.upc.edu/simeon.michael.ball/hassedirection.pdf) on this quotient set, then compare densities on affine lines over $H$ by their second moment. The direction hypotheses, transfer to the line count and final density loss still need verification.
