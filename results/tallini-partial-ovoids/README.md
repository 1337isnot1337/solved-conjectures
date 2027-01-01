# Strictness in Tallini’s partial ovoid bound

**Lean status:** partial. Lean proves the bound $`q^2-q`$ for every odd $`q\ge5`$ ([formalization scope](FORMALIZATION.md)).

How many points can one choose in symplectic projective three-space over $`\mathbb F_q`$ with no two perpendicular? Write $`\mu(q)`$ for this number. In the generalized quadrangle $`W(3,q)`$ the chosen points form a partial ovoid. Equivalently, $`\mu(q)`$ is the maximum size of a partial spread of the parabolic quadric $`Q(4,q)`$.

**Tallini’s bound $`q^2-q+1`$ is attained at just one odd order, $`q=3`$.** For every odd prime power $`q\ge5`$ we prove

```math
 \mu(q)\le q^2-q.
```

This settles Conjecture 10.4 of C. P. Anil Kumar and S. K. Prajapati, https://arxiv.org/pdf/1601.04133v3#page=27 . In their non-commuting structure $`M`$ it gives $`\omega(M)\le q(q-1)-1`$ for those orders. Even orders have $`\omega(M)=q(q-1)`$. Thus no polynomial gives $`\omega(M)`$ on all sufficiently large prime powers, as asserted in Conjecture 10.5.

**For odd $`q\ge7`$ the gap is larger.** We prove

```math
 \mu(q)\le q^2-\frac{3(q-1)}2 .
```

For example, the upper bounds at orders 7, 9 and 11 drop from 43, 73 and 111 to 40, 69 and 106.

**How large is the gap at large odd orders?** For odd prime powers $`q\ge10^6`$ we prove

```math
 \mu(q)\le q^2+1-\frac29 q^{3/2}.
```

The original strictness and linear gap use a projection count. A line containing two or more chosen points splits the other points into rows and columns. A projection of one row and a projection of one column must avoid each other. This forces many repeated values. The geometry of the plane sections limits how many repetitions the two families can supply together.

- [Strictness and the non-commuting consequence](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/tallini-strict.md) use only elementary counting and linear algebra.
- [The larger gap](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/linear-gap.md) uses the planar Kakeya bound and Segre’s theorem on ovals. It includes the case in which no three points are collinear.
- [The superlinear deficiency](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/global-gap.md) sums the projection inequality over all lines meeting the set in exactly two points. If the deficiency were too small, two plane sections would contain large arcs on conics. Matching their secants would produce two perpendicular points of the set.
- [The sharper deficiency](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/density.md) counts pairs of polar lines and uses a [plane theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/simple-points.md) that allows collinear triples at the outset. The number of tangents is determined by the full section, while the interpolation only needs points on no trisecant.
- [A construction by digits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/ovoid-digits.md) gives $`\mu(p)\ge p^{3/2}/64`$ for prime fields and $`\mu(q)\ge q^{1+1/28}`$ for all prime powers. The prime-field bound enters the next construction.
- [Sources, priority search, independent review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/audit.md) explain what was verified. The strictness bound has a [Lean proof](FORMALIZATION.md). The remaining proofs in this folder are written only.

## Constructions and the density question

At all prime powers, including those of odd characteristic, we obtain

```math
 \mu(q)\ge1+\frac{q^{4/3}}{64},\qquad
 \mu(s^3)\ge 1+s^5,\qquad
 \mu(s^2)\ge 1+s^2+s^3
```

where $`s`$ is any prime power. A [cubic norm and trace fibres](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/cubic-lift.md) give the last two estimates. To obtain the first, use polynomial representatives in place of a subfield and [one further coordinate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/extra-coordinate.md). The [range of the transfer](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/transfer-range.md) explains exactly when three additive maps preserve every product pairing required by this method.

These are partial results on [Question 10.3](https://github.com/1337isnot1337/solved-conjectures/issues/3100). It remains open here whether $`\mu(q)/q^2`$ tends to one, has a limit or even stays bounded away from zero through odd prime powers. The [supplementary review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tallini-partial-ovoids/density-audit.md) covers both new bounds and two further finite checks.

## The exceptional order

To see equality at order three, use representatives $`(1,x,y,z)`$ and pairing $`z'-z+xy'-yx'`$. The affine triples $`(0,t,-t)`$ and $`(1,t,1)`$ for $`t\in\mathbb F_3`$ give six points. Within each family the pairing is a signed difference of parameters, and between the families it is 1 in the indicated order. The point $`(0,0,0,1)`$ pairs nontrivially with all six. Tallini’s bound gives the matching upper bound.

OpenAI Codex and Cinna Davis. OpenAI Codex developed the arguments and wrote the checks. The original strictness result is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3073 . The asymptotic supplement is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3100 .
