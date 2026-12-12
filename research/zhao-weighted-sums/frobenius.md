# A third check using Frobenius

[Zhao’s question](README.md) · [Earlier bound and source](audit.md#prior-bound-from-coding-theory) · [Small-field check](check_frobenius.py)

**Reduction, 12 December 2026.** The following construction replaces the fourth and third ordinary moments by a single quadratic expression involving Frobenius. It describes every collision by one orthogonal matrix over the prime field acting on all coordinates. Finding a sufficiently large set excluding the remaining configurations is open here.

## Exact collision criterion

Let $`p\gt3`$ be a prime congruent to three modulo four, $`m`$ a positive odd integer and $`K=\mathbb F_{p^m}`$. Write

```math
F(t)=(t,t^2,t^{p+1}).
```

For an ordered triple in $`K^3`$ set

```math
c=(x+2y+3z)/6,\qquad a=c-z,\qquad b=(x-y)/3.
```

These coordinates give

```math
x=c+a+2b,\qquad y=c+a-b,\qquad z=c-a.
```

Two triples have equal sums $`F(x)+2F(y)+3F(z)`$ if and only if their centers $`c`$ agree and

```math
\binom{a'}{b'}=U\binom{a}{b}
\quad\text{for some }U\in\mathrm O_2(\mathbb F_p).
```

Here $`U^{\mathsf T}U=I`$. In particular the same two-by-two matrix works at every coordinate of a prime-field basis, regardless of $`m`$.

**Proof.** In the new coordinates the weighted sum divided by six is

```math
\big(c,\ c^2+a^2+b^2,\ c^{p+1}+a^{p+1}+b^{p+1}\big).
```

This follows on expanding, since Frobenius fixes each integer coefficient. An orthogonal matrix over the prime field preserves both forms, giving one direction.

For the converse, $`-1`$ is a nonsquare in $`K`$ as $`p^m\equiv3\bmod4`$. Adjoin $`i`$ with $`i^2=-1`$, and use the bar for conjugation over $`K`$. Write $`w=a+ib`$. If $`w=0`$ then $`w'=0`$ by equality of the norms. Otherwise $`w\bar w=w'\bar w'\ne0`$. Also $`i^p=-i`$, so

```math
w^{p+1}+\bar w^{p+1}=2(a^{p+1}+b^{p+1}).
```

The conjugate powers thus have the same sum and product for the two triples. Consequently $`w'=\eta w`$ or $`w'=\eta\bar w`$, where $`\eta^{p+1}=1`$. In particular $`\eta^{p^2}=\eta`$. Write $`\eta=u+iv`$ with $`u,v\in\mathbb F_p`$. Since $`u^2+v^2=1`$, multiplication by $`\eta`$ is a prime-field orthogonal matrix, and conjugation is a reflection. This proves the criterion.

## A formulation without extension fields

Take a set $`S\subseteq\mathbb F_p^m`$. For every $`c,a,b\in\mathbb F_p^m`$ consider the triple

```math
(c+a+2b,\ c+a-b,\ c-a).
```

The condition needed is that if this triple and the one formed after applying $`U`$ to $`(a,b)`$ both lie in $`S^3`$, they coincide or $`b=b'=0`$ and $`a'=-a`$. This last case is exactly the permitted exchange. Equivalently, equality of the two weighted vector sums and of the two weighted sums of matrices $`tt^{\mathsf T}`$ must force triviality.

Indeed, the matrix identity after centering says that $`aa^{\mathsf T}+bb^{\mathsf T}`$ is unchanged. It follows from the displayed orthogonal criterion. Conversely, applying the symmetric matrix identity to the quadratic polynomials giving each coordinate of $`t^2`$ and $`t^{p+1}`$ in a basis gives equality of the last two field checks. Frobenius is linear over $`\mathbb F_p`$, so both checks really are quadratic.

If this condition holds, encode the three entries of $`F(t)`$ as $`3m`$ digits in radix $`6p`$ and translate by one. There are no carries and equality of integer sums implies equality of field sums. This gives $`|S|`$ admissible integers up to $`(6p)^{3m}`$. Sizes $`p^{m-o(m)}`$ as $`p,m`$ grow would give the desired exponent on these scales. For all interval lengths one would also need successive logarithmic scales to have ratio tending to one.

## Remaining obstruction

Taking the full field fails. For example reflection in the first axis fixes $`a`$ and sends $`b`$ to $`-b`$. When $`b\ne0`$ this gives a forbidden collision. In this case $`z=z'`$, and the other four parameters form a fixed affine pattern, all lying on the same line. General orthogonal matrices can give configurations spanning a plane. The reduction supplies no estimate near full size for sets excluding all of them.

The calculation is self-checked. It gives neither an unconditional improvement of the earlier exponent nor a solution of Zhao’s question. No independent review or Lean verification.
