# A half-rank bound for testing the max-flow min-cut property

OpenAI Codex and Cinna Davis · 27 December 2026

[Research issue 2448](https://github.com/1337isnot1337/solved-conjectures/issues/2448#issuecomment-8108118775) · [ProofAtlas 256](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-packing-implies-mfmc)

**Reviewed written proof.** The question just after Conjecture 3 in
[Abdi and Schwarcz, page 28](https://arxiv.org/pdf/2606.16543v2#page=28)
asks for a test of the max-flow min-cut property of an ideal clutter
with a bound $cn$ on the minimum cover weight of a witness, for some
absolute $c\lt 1$. We obtain $c=1/2$. The
[Conforti–Cornuéjols conjecture](https://www.sfu.ca/~mdevos/notes/pack-cover/Cornuejols.pdf#page=12)
and the proposed bound of two in Conjecture 3 remain open.

## The test

Let $H$ be a finite clutter on $n$ elements. Its members are nonempty
sets, none containing another. Write $a_E$ for the incidence vector of
a member $E$. A cover meets every member. For a nonnegative integer
vector $w$, let $t(w)$ be the minimum weight of a cover and $p(w)$ the
maximum number of members, repetitions allowed, whose incidence
vectors sum to at most $w$. The max-flow min-cut property (MFMC)
requires equality for every such $w$. The clutter is ideal if the
polyhedron of nonnegative vectors $x$ satisfying $a_E\cdot x\ge 1$
for every member is integral.

**Theorem.** Suppose $H$ is ideal and fails MFMC. Among vectors
with $p(w)\lt t(w)$, minimize $t=t(w)$, then minimize the sum of the
coordinates. Let $k$ count the positive coordinates. Delete the zero
coordinates and discard every member using them. In this restriction
call a member exact if it meets each minimum-weight cover once.
Let $r$ be the real rank of the exact incidence vectors. Then

```math
p(w)=t-1,\qquad 2t\le r\le k-2,\qquad
\sum_i w_i\le t(k+1-2t)\le\frac{(k+1)^2}{8}.
```

Every element of the original clutter belongs to some minimum-weight
cover. In particular a failure on $n$ elements can be detected at cover
weight at most $`\lfloor(n-2)/2\rfloor`$.

Abdi and Schwarcz's [Theorem 14](https://arxiv.org/pdf/2606.16543v2#page=11)
gave the bounds $`t\lt n-2\sqrt n+1`$ and
$`\sum_i w_i\lt ((n-1)/2)^2`$. Their approach uses the exact members
and the rank of the minimum covers. The new step below is the lower
bound $2t\le r$. The choice of a **least cover value** matters.
The argument makes no assertion about the value at every
coordinatewise minimal failure.

## A lemma on integer sums

Let $A$ be a finite set of integer vectors of real rank $r$.
Assume a linear functional $h$ takes value one on each generator in $A$
and integer values on integer vectors. Let $K$ be their nonnegative
real cone. Call an integer vector in $K$ a hole if it is not a sum of
generators, allowing repetition and the empty sum. Its degree is its
value under $h$.

**Lemma.** If there is a hole, the least degree $t$ of one satisfies
$2t\le r$.

*Proof.* Suppose $2t>r$ and fix a hole $w$ of degree $t$.
Choose a representation

```math
w=\sum_{a\in S}\lambda_a a,\qquad \lambda_a>0,
```

with smallest support. The vectors in $S$ are independent. Otherwise
a dependence lets us vary the coefficients until one vanishes while
all remain nonnegative. Each coefficient is less than one, since
otherwise $w-a$ belongs to $K$ and decomposes by minimality.
Consequently

```math
z=\sum_{a\in S}a-w=\sum_{a\in S}(1-\lambda_a)a
```

is an integer vector of $K$ of degree $|S|-t\le r-t\lt t$.
It is a sum of generators.

All sufficiently large integer multiples of $w$ are sums of generators.
Indeed the independent integer vectors give rational coefficients
$\lambda_a$. Take a common denominator $q$ and, for each positive integer $N$,
choose $0\le j\lt q$ with $q$ dividing $N+j$. Then

```math
Nw=jz+\sum_{a\in S}\big((N+j)\lambda_a-j\big)a .
```

All coefficients on the right are integers. They are nonnegative
for all sufficiently large $N$ since $j$ is bounded and the
$\lambda_a$ are positive.

We show that whenever $2u$ is a sum of generators and $u$ is integral,
$u$ is also a sum. In a list representing $2u$, take a minimal nonempty
sublist whose sum has even coordinates. Repeat on the remainder, which
again has even sum, until no rows remain. Each sublist has even size
$2s$, by applying $h$. Its size is at most $r+1$ because deleting any
one occurrence leaves a linearly independent list modulo two.
Indeed an odd determinant is nonzero over the reals.

Half the sum of this sublist is an integer vector of degree
$s\le(r+1)/2\le t$. It decomposes by minimality if $s\lt t$.
If $s=t$, its $2t$ vectors are dependent over the reals. On this
list start with all coefficients $1/2$ and add a dependence, scaled
and signed so the largest absolute change is $1/2$ and some change
is positive $1/2$. The new coefficients are nonnegative with at
least one equal to one. Subtract the corresponding generator.
The remainder is integral, lies in $K$ and has degree $t-1$, so it
decomposes. This proves the halving assertion, including equality.
Starting with a sufficiently large power of two times $w$ now gives a
decomposition of $w$, a contradiction. ∎

The factor in the lemma is sharp, even for zero-one vectors. Take two
disjoint cycles of the same odd length $s\ge3$. For each edge use the
vector consisting of a leading one followed by its vertex incidences.
The degree is the leading coordinate. The $2s$ vectors are independent,
since a dependence would alternate signs around either odd cycle.
In any expression for an integer vector, adjacent edge coefficients on
a cycle sum to an integer. Hence their fractional parts are either all
zero or all one half on that cycle. The leading coordinate rules out
half coefficients on just one cycle. The half-sum of all generators
therefore gives a least hole, of degree $s$. This example concerns
the lemma alone.

## Applying the lemma

All weights and values on the restriction extend to the original
clutter by assigning zero to the removed coordinates. Covers extend
by adding all removed elements, and packings cannot use a removed
element. Ideality is inherited since projecting away those coordinates
gives precisely the restricted covering polyhedron.

Every positive-capacity element belongs to some minimum cover.
Otherwise decreasing that coordinate by one preserves the cover value
and the gap, contrary to our choice. Decreasing any positive coordinate
therefore drops the minimum by one. The smaller value packs by
minimality, so $p(w)=t-1$.

By ideality and linear programming duality there is a fractional
packing of value $t$. For any minimum cover its total load on that
cover is at least $t$ and at most $t$. Thus every positive member
is exact and every coordinate in that cover is saturated. These covers
together contain all coordinates. It follows that $w$ lies in the cone
of the exact vectors, and evaluation on one fixed minimum cover gives
the required integer degree functional $h$. An integral decomposition
of $w$ would pack $t$ members.

Conversely, for every integer vector $v$ in this cone, the given
nonnegative real expression has coefficient sum $h(v)$. Each original
minimum cover has $v$-weight $h(v)$, and every cover has weight at
least $h(v)$. Hence $t(v)=h(v)$. If $h(v)\lt t$, a packing of this
size exists by the choice of $w$. The same tightness argument on the
original minimum covers shows that this packing uses only exact rows
and sums to $v$. Thus $w$ is a least-degree hole in this cone. The
lemma gives $2t\le r$.

Let $d$ be the largest size of an exact member. Each exact member
has at least three elements. Indeed subtracting the incidence vector
of an exact member of size at most two would leave every minimum
cover at weight $t-1$ and every other cover at weight at least
$(t+1)-2$. A packing of size $t-1$ could then be extended by that
member.

For each element of an exact member of size $d$ choose a minimum cover
containing it. Their restrictions to this member are the $d$ unit
vectors. Subtracting the first cover from the others gives $d-1$
independent vectors perpendicular to all exact rows. Hence
$r\le k-d+1\le k-2$. The fractional packing has total load at most
$td$. Now $d\le k+1-2t$, and maximizing the resulting quadratic proves
the asserted total weight bound. ∎
