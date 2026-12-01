# Which quadratic seed families can repeat?

A possible proof of infinitude would start from a genuine solution with product $R(t_0)$ and stay inside the same family by updating $t$ to $T(t)$ each time it appends primes. Here $R$ is a quadratic polynomial over $\mathbb Q$ with positive leading coefficient and $T$ is a nonconstant polynomial over $\mathbb Q$. We classify the polynomial identities compatible with this plan for one or two appended primes. Success on infinitely many distinct integer parameters forces any such identity to hold as a polynomial identity.

Suppose $R$ has two distinct roots. A quadratic with a repeated root takes values in a single rational square class, which contains at most one positive squarefree integer. It cannot supply an infinite sequence of increasing solution products.

**One factor.** The new factor must be $R+1$ and the update requires $R(T)=R(R+1)$. Such a rational polynomial update exists exactly when, after an invertible rational affine change of parameter, $R(t)=t(t+1)$.

**Two factors.** Let $Q,S$ be prime candidates that exceed $R$ at sufficiently large inputs. Their exact conditions are

```math
 (Q-R)(S-R)=R^2+1,\qquad R(T)=RQS .
```

Assume the nonconstant candidates are irreducible over $\mathbb Q$. This is necessary for each to take prime values at infinitely many integer parameters: a rational factorization into positive-degree polynomials would give two unbounded integer factors after clearing fixed denominators. Then one gap $d=Q-R$ or $d=S-R$ must be constant. Up to order, all identities are exactly

```math
 R(t)=t(t+1)/d,\quad Q=R+d,\quad S=R+(R^2+1)/d,\quad
 T=R(R+d)\ \text{or}\ -1-R(R+d),
```

after an invertible rational affine change of parameter. Here $d$ is positive and rational; even one specialization with integer seed and integer new factors makes $d$ an integer. The list describes the possible identities and does not assert that their prime candidates always specialize to primes. In particular, a balanced split in which both new factors are quadratic cannot self-repeat in a quadratic seed family.

## Why a balanced split fails

The polynomial $R^2+1$ has degree four and no real roots, so its rational factors of positive degree are even-degree. If neither gap is constant, both have degree two. Their eventual positivity makes $Q,S$ quadratic with positive leading coefficients and forces $T$ to have degree three. The two-factor identity also gives $QS=1+R(Q+S)$, hence

```math
 R(T)\equiv R\pmod{R^2}.
```

The two roots of $R$ map to roots of $R$ under $T$. If $R$ is irreducible, the two images must be distinct, since conjugation interchanges the roots and neither root is rational. If $R$ splits with distinct rational roots $u,v$, the two cubics $T-u,T-v$ are coprime and their product, up to a rational constant, is $RQS$. Each cubic must receive a linear factor, because $Q,S$ are irreducible quadratics. Thus each receives exactly one root of $R$ in this case as well.

Write $R(t)=a(t-h)^2+\kappa$. On the two roots, $T$ is therefore either the identity or their interchange $t\mapsto2h-t$. Replacing $T$ by $2h-T$ if necessary leaves $R(T)$ unchanged and gives $R\mid T-t$. But $R(T)-R(t)=a(T-t)(T+t-2h)$, whose second factor modulo $R$ is a nonzero constant times $R'(t)$. This factor is coprime to $R$. Consequently $R^2\mid T-t$, impossible for a cubic $T$.

The same congruence gives an obstruction beyond quadratic seeds. For any squarefree irreducible seed polynomial $R$ for which the field of one root contains no other root, a two-prime update with both gaps of degree $\deg R$ would again have cubic $T$. The root-field hypothesis forces $R\mid T-t$. Polynomial expansion at $t$ and coprimality of $R'$ give $R^2\mid T-t$, ruling this out for $\deg R\ge2$.

## The square identity for a constant gap

For $x=R(t)$ and constant gap $d$, let $V=x(x+d)$. The other candidate satisfies $dS=V+1$. Thus the new product is $V(V+1)/d$ and

```math
 4ad(T-h)^2=(2V+1)^2-(1+4d\kappa).
```

Over the algebraic closure, a difference of the two polynomial squares on the right and left cannot be a nonzero constant: its linear factors in the two square roots would both have to be constant, but $V$ is nonconstant. Therefore $\kappa=-1/(4d)$ and $4ad$ is a square in $\mathbb Q$. The latter follows by comparing leading coefficients of the two polynomial squares. It follows that $R$ is affinely equivalent to $t(t+1)/d$. In that normalization the two possible $T$ follow by solving $T(T+1)=V(V+1)$. Direct substitution verifies them. For a single appended prime replace $d$ by one and $V$ by $x$ in the same square argument.

## Integrality along a parameter progression

For any fixed nonstandard integer gap $d>1$ from an even solution, each $p\mid d$ is $1\pmod4$. At this prime the earlier lift calculation shows that inputs supporting $h$ integral iterations of the constant gap occupy $2^h$ classes modulo $p^{h v_p(d)}$. Their $p$-adic measure tends to zero as $h$ grows. [Fixed-gap lift proof](whole-seed-iteration.md)

For any nonconstant rational polynomial seed $R(t)$, no whole nonempty arithmetic progression of integer parameters can support integral iterations to every depth with this gap. Indeed the progression is dense in a $p$-adic ball. Choose an integer parameter there where $R'$ does not vanish. A sufficiently small ball about it is mapped onto a ball by the $p$-adic inverse function theorem. For each finite depth the surviving set of inputs is a closed union of residue balls. If every integer of the progression supported all depths, continuity and density would place the whole image ball in every surviving set, contradicting their measures tending to zero. Removing a finite initial part of the progression does not affect this argument.

An exceptional starting parameter could still survive. Even the standard case would need actual primality through infinitely many updates of a genuine seed. The full problem allows changing the gap, changing the parametrization, larger blocks of primes, and solutions outside nested families. [Original question](README.md) · [Two-prime identity, Sondow–MacMillan, Proposition 1](https://arxiv.org/abs/1812.06566)
