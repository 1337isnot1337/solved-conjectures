# The square growth criterion

Let $`\bar j=S^j0`$ and take external integers $`m\ge0`$ and $`n\ge1`$. Use three numeral terms

```math
M=\bar m,\qquad N=\bar n,\qquad C=\overline{mn}.
```

The product in the subscript defining the last numeral is computed outside PA. We seek a single bound for the lengths in lines of proofs of $`M\cdot N=C`$. The case $`n=0`$ is immediate.

## Syntax and line costs

Use the [postulates on p. 82 of Kleene](https://www.cs.cornell.edu/courses/cs5860/2014fa/documents/Kleene-Introduction%20to%20Meta%20Mathematics-pg%2082.pdf). Order is a fixed formula defined by addition. Squares and other fixed powers expand to products. Quantities denoted by differences below are explained by fixed formulas over naturals. All bracketing in repeated term templates is fixed throughout.

We will use the following conventions about uniform cost.

1. Each fixed PA theorem in a fixed number of variables has a fixed proof of its universal closure. Postulate 10 instantiates each quantifier with an arbitrary free-for-substitution term in a bounded number of lines including modus ponens. This applies to fixed semiring laws, order facts and congruence in a **fixed** context.
2. Each fixed propositional inference template has a fixed derivation with formula slots. For generalization one can prefix a theorem with a fixed true antecedent, use rule 9 and detach. For elimination of an existential premise use rule 12 on an implication with a fresh variable absent from its conclusion. In using a bounded number of temporary hypotheses, the ordinary deduction transformation acts once per line per discharged hypothesis with fixed overhead. For instance under a hypothesis independent of the quantified variable, curry the antecedents together before rule 9 and separate them afterwards. For rule 12 first move the other antecedent into the consequent. All bound variables are chosen fresh, and the hypotheses outside the rules are independent of the generalized variables. No such operation traverses an instantiated formula by logical depth.
3. Uniformly in external $`j`$ there are bounded proofs of

```math
\forall t\quad S^j t=\bar j+t .
```

Indeed the base uses addition by zero. At the step $`S^j(St)`$ is literally $`S(S^j t)`$, so successor congruence and the addition recursion suffice. Apply postulate 13 and generalize. This also yields bounded proofs of numeral addition. Compare [Hrubeš, Lemma 1](https://users.math.cas.cz/~hrubes/PDFs/KCMinus-JSL.pdf).

In particular we do **not** assume bounded-cost replacement of equals inside arbitrary terms. Literal expression identities, indicated by $`\equiv`$, require no equality inference.

## Terms

For state $`s=(x,z)`$ and input $`y=(u,v)`$ define

```math
\begin{aligned}
\sigma s&=(Sx,S^m z),
\\ X_i&=S^i x,\qquad Z_i=S^{mi}z,
\\ a_i(s)&=(X_i+1)^2(M X_i+C+1),
\\ b_i(s)&=(X_i+1)^2(Z_i+M N+1),
\\ F_{a,b}(u,v)&=(u^2+v^2+a^2+b^2,\ 2uv+2ab).
\end{aligned}
```

Pairs are notation for two terms. Write $`F_i(s)`$ for the map with these tags $`a_i(s),b_i(s)`$. Define

```math
Q_s(y)=F_0(s)\big(F_1(s)(\cdots F_{n-1}(s)(y)\cdots)\big).
```

Use repeated textual substitution. The two output terms can be very long. As $`X_i(\sigma s)\equiv X_{i+1}(s)`$ and likewise for $`Z_i`$, we have the literal identity

```math
Q_s(F_n(s)(y))\equiv F_0(s)(Q_{\sigma s}(y)).
```

Write $`Q_s=(P_s,R_s)`$. The assertion $`q_s(y)=d`$ abbreviates $`P_s(y)=R_s(y)+d`$. For arbitrary state and input, existence and uniqueness of such a natural follow at bounded cost from the outermost map alone, as $`n\ge1`$. Indeed the difference of the components of $`F_{a,b}(u,v)`$ is

```math
(u-v)^2+(a-b)^2.
```

Here each squared difference abbreviates the square of a natural distance. Distance $`h`$ between $`a,b`$ means $`a=b+h`$ or $`b=a+h`$. The identity after moving negative summands across the equality is one fixed PA theorem by cases. For example $`q_s(y)^2\le B`$ throughout means that some $`d`$ satisfies $`P_s(y)=R_s(y)+d`$ and $`d^2\le B`$.

## Criterion

Suppose that uniformly in $`m,n`$ the following sentences have proofs of bounded line count in Kleene's PA.

```math
\exists K\,\forall u\,\forall v\quad
\big(u=v\ \longrightarrow\ q_{(0,0)}(u,v)^2\le K(u+1)\big).
```

Then $`M N=C`$ also has bounded proof length uniformly in $`m,n`$.

**Proof.** Take a witness for the estimate. With

```math
D=(N+1)^2(M+M N+C+1)
```

increase the witness if necessary to $`K\ge 3+2D^2`$, using a fixed monotonicity fact. Suppose $`M N\ne C`$. For any state with $`z=Mx`$ write $`H=x+1`$. The tags satisfy

```math
\begin{aligned}
|a_0(s)-b_0(s)|&\ge H^2,
\\ a_n(s)=b_n(s)&=(x+N+1)^2(Mx+M N+C+1)\le D H^3.
\end{aligned}
```

The first line cancels $`Mx`$ and uses separation of unequal naturals. In the second, use $`S^n x=N+x`$ and $`S^{mn}z=C+z`$ from the successor lemma. In particular, this step does not replace $`M N`$ with $`C`$. Also $`S^m z=M(Sx)`$. All these calculations use only fixed contexts after exposing the indicated successor runs.

Apply induction on $`x`$ to the formula

```math
\exists z\ \Big(z=Mx\ \land
\ \forall u\,\forall v\,
\big(u=v\ \longrightarrow\ q_{(x,z)}(u,v)^2\le K(x+1)^6(u+1)\big)\Big).
```

The base uses the actual witness term zero. At the step take the old witness $`z`$ and use $`S^m z`$ as the new witness. For arbitrary $`u=v`$ take $`(U,V)=F_n(s)(u,v)`$ as a pair of **terms**. The tag equalities imply

```math
U=V,\qquad U+1\le(3+2D^2)H^6(u+1)^2.
```

Instantiate the two universal quantifiers of the induction hypothesis separately with those two terms. By the literal identity and the difference formula,

```math
q_s(U,V)=q_{\sigma s}(u,v)^2+|a_0(s)-b_0(s)|^2.
```

Consequently

```math
\begin{aligned}
q_{\sigma s}(u,v)^4
&\le q_s(U,V)^2
\\ &\le K H^6(U+1)
\\ &\le K^2 H^{12}(u+1)^2 .
\end{aligned}
```

Order reflection by squaring on naturals gives the required bound, even with $`H^6`$ in place of $`(H+1)^6`$. The possible equality of the **values** of the two input terms never requires identifying those terms inside the long composition. Keeping $`z`$ existential plays the same role for the moved state.

Finally instantiate the induction conclusion at $`x=K`$ and take the two input terms zero. With $`H=K+1`$, the outer tag separation alone gives

```math
H^8\le q_{(K,z)}(0,0)^2\le K H^6,
```

which is impossible. Discharge the assumptions. The proof uses a fixed number of instances of the conventions above and one induction after the successor lemma. Thus the line bound is independent of both external indices. This proves the criterion.

## Consequence and gap

As in [Hrubeš, Theorem 2](https://users.math.cas.cz/~hrubes/PDFs/KCMinus-JSL.pdf), a bound for multiplication would refute Kreisel's conjecture. For clarity, apply the Diophantine representation theorem to the computably enumerable relation that machine $`e`$ halts on input $`x`$. Move negative monomials across the equation to get two fixed natural-coefficient polynomials. After fixing $`e`$ by a numeral, let $`A_e(x)`$ assert existence of the witnesses to this equality. Some total machine has $`\forall x\,A_e(x)`$ unprovable in PA, since otherwise enumeration of PA proofs would enumerate exactly the total machines by soundness in the standard naturals, contrary to non-enumerability of totality. For this machine take numerical witnesses separately at each input. The fixed polynomials evaluate to the same numeral in bounded lines by numeral addition and the hypothetical multiplication bound. Fixed-context congruence and a fixed number of existential introductions finish each instance.

For each individual pair of external indices the criterion's hypothesis sentence is true and provable. At the initial state all corresponding tags agree by ordinary numeral evaluation, so every equal input pair gives equal outputs by iterating the difference identity. That argument has a number of iterations depending on $`n`$. The **uniform bound on proof lines** remains missing. The [recurrence obstruction](obstruction.md) explains why dropping the internal term structure loses essential information.
