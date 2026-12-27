# Strictness in Tallini’s partial ovoid bound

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

**The deficiency grows faster than linearly.** For some absolute $`c\gt0`$ and all sufficiently large odd prime powers we prove

```math
 \mu(q)\le q^2+1-cq^{5/4}.
```

The three inequalities use the same projection count. A line containing two or more chosen points splits the other points into rows and columns. A projection of one row and a projection of one column must avoid each other. This forces many repeated values. The geometry of the plane sections limits how many repetitions the two families can supply together.

- [Strictness and the non-commuting consequence](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/tallini-strict.md) use only elementary counting and linear algebra.
- [The larger gap](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/linear-gap.md) uses the planar Kakeya bound and Segre’s theorem on ovals. It includes the case in which no three points are collinear.
- [The superlinear deficiency](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/global-gap.md) sums the projection inequality over all lines meeting the set in exactly two points. If the deficiency were too small, two plane sections would contain large arcs on conics. Matching their secants would produce two perpendicular points of the set.
- [A construction by digits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/ovoid-digits.md) gives $`\mu(p)\ge p^{3/2}/64`$ for prime fields and $`\mu(q)\ge q^{1+1/28}`$ for all prime powers. This gives partial progress on Question 10.3. Neither a positive quadratic density for every odd order nor the limiting density follows.
- [Sources, priority search, independent review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/audit.md) explain what was verified. The proofs are written and have no Lean formalization.

To see equality at order three, use representatives $`(1,x,y,z)`$ and pairing $`z'-z+xy'-yx'`$. The affine triples $`(0,t,-t)`$ and $`(1,t,1)`$ for $`t\in\mathbb F_3`$ give six points. Within each family the pairing is a signed difference of parameters, and between the families it is 1 in the indicated order. The point $`(0,0,0,1)`$ pairs nontrivially with all six. Tallini’s bound gives the matching upper bound.

OpenAI Codex and Cinna Davis. OpenAI Codex developed the arguments and wrote the checks. The tracking issue is https://github.com/1337isnot1337/solved-conjectures/issues/3073 .
