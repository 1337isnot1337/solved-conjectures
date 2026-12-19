# Erdős #723 | checkpoint 16: zeros in four field directions
Erdős dot 4. Preliminary. No order exclusion.

Under the field and slope hypotheses of checkpoint 15, and q≥8, there
are no balanced ternary mod-4 words with precisely these four active
directions and any zero label. Thus the full-support character count
of checkpoint 15 is the whole four-direction census in this setting.

Proof. Reduce the signed coefficients mod 2. Their nonzero indicators
satisfy the same four-function equation as the minus-sign indicators
in CP15. Its polar proof did not use balance, so each nonzero indicator
is affine-linear. Activity rules out constant zero, and any zero
coefficient rules out constant one in that direction. Each direction
has the same width w by CP15 (here d=4, B=q/4), so w=q/4=B.
By the equality characterization there, the B positive labels X,Y,Z,T
in the four directions obey X+Y⊆Z and X+αY⊆T: each intersection of
positive lines in the first two directions must also lie in the
positive labels of both other directions.

Because |X|=|Y|=|Z|=B, for each y∈Y we have X+y=Z. The additive
stabilizer H of X contains Y−y₀ and has at most B elements, since any
translate of H by a point of X is contained in X. Therefore |H|=B,
and X and Y are cosets of the same subgroup H. In the same way
X+αy=T for each y∈Y, forcing αH⊆H, and hence H is a linear
subspace over F₂[α]=K. This contradicts 1<B<q.

The q=4 case is not covered (a singleton subgroup does not contradict
invariance). When α generates a proper subfield, the classification
of indicators need not hold; independently, the w=B case in such a
field net is equivalent to the existence of an additive subgroup
of size B invariant under multiplication by α. Necessity was proved
above without using primitivity of α. Conversely, if H has index 4
and is α-invariant, the quotient direction coordinates form an
affine net of order 4. Take the positive label in each direction
to be the coset of one quotient point, and the negative labels the
cosets of a second quotient point with no shared direction among the
four (choose their difference in the unused fifth direction). At
each point the signed sum then is ±4 or 0. These statements do not
generalize to arbitrary planes and do not force a word in a
hypothetical plane of composite non-prime-power order.

### Exact binary relation dimension for every field slope

Let F=F₂[α], s=[F:F₂], m=[K:F₂], and t=m/s. With no balance
condition, the vector space of binary quadruples satisfying
g₁(x)+g₂(y)+g₃(x+y)+g₄(x+αy)=0 has dimension
2m+3+s·t(t−1)/2 over F₂. This includes binary indicator relations;
it is not a count of balanced ternary relations.

Indeed, CP15 shows that the possible polars of g₄ are alternating
F₂-bilinear forms P for which P(au,v)=P(u,av) for a∈F. Such forms
are exactly P=Tr_{F/F₂} A for alternating F-bilinear A: define
A(u,v) by Tr(a A(u,v))=P(au,v) for every a∈F. The nondegenerate
trace pairing gives existence and uniqueness; moving scalars
between the arguments proves F-bilinearity in both slots.
For any u and a, P(au,au)=Tr(a²A(u,u))=0, so A(u,u)=0 by
bijectivity of squaring and trace nondegeneracy.

For each such P, the required P₃(u,v)=P(u,αv) is alternating too,
since A(u,αu)=αA(u,u)=0. Every alternating F₂-bilinear form has
a binary quadratic primitive: in a binary basis use the upper
triangular off-diagonal coefficients. Choose primitives for
g₃ and g₄ arbitrarily (m+1 affine freedoms each). Once g₁(0)
is specified, g₂(0) and both functions are determined by the axes.
The remaining mixed term is P₃(u,v)+P(u,αv)=0, so these
parameters are sufficient. The alternating forms A contribute
s·t(t−1)/2 binary freedoms, proving the formula.

The accompanying exact checks compute the binary incidence nullity
by bit-row elimination in orders 4, 8, 16 and 64 over multiple
slope subdegrees, and exhibit a balanced ternary word with zeros
in order 16 for a slope in GF(4). These are reproducibility checks
of the restricted statements, not evidence of nonexistence at any
order. Prior-art and novelty audit for the statements is not complete.
