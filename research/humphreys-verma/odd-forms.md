# A character test for lifting in odd characteristic

Working notes for <https://github.com/1337isnot1337/solved-conjectures/issues/3038>. Let $G$ be connected, semisimple and simply connected over an algebraically closed field of odd characteristic $p$. Assume $w_0=-1$. Set $N=G_1$, $H=G/N$, $\delta=(p-1)\rho$ and $S=L(\delta)$. Treat characters of $H$ as untwisted characters, so actual torus weights on inflation are multiplied by $p$. Write $\Phi$ for the linear operator on the character ring sending the Weyl character of $\delta+p\eta$ to the Weyl character of $\eta$, and all other Weyl characters to zero. By linkage and the Steinberg tensor product for induced modules this computes the character of $\mathrm{Hom}_N(S,-)$.

Fix a maximal torus $T$, its weight lattice $X$, and a restricted dominant weight $\lambda$. Let $P=\widehat Q_1(\lambda)$ with its usual $NT$-structure, let $L=L(\lambda)$, and let $\epsilon$ denote the symmetry sign of a nondegenerate $G$-invariant form on $L$. We test lifting $P$ to $G$ through a group of isometries. Then only the skew-adjoint part of the radical can contribute an obstruction. All characters of $N$-multiplicity spaces below are untwisted. When such a character multiplies a character for $NT$, it is first inflated.

## Recovering the character

The modules $W_i=S\otimes L(\delta-i)$ for restricted $i$ give a triangular basis for $NT$-projective characters over the group ring of $pX$. Indeed
```math
m_{ij}=\mathrm{ch}\,\mathrm{Hom}_N(L(j),W_i)
       =\Phi(\mathrm{ch}\,L(j)\,\mathrm{ch}\,L(\delta-i)).
```
A nonzero entry forces $j-i$ to lie in the positive root cone, since any constituent with a Steinberg restricted part has highest weight $\delta+p\eta$ and is bounded by $j+\delta-i$. For $j=i$ the weight $\delta$ is the highest weight with multiplicity one. Thus $m_{ii}=1$. Since the projectives have the same simple head and socle for $NT$, this proves the assertion. Inverting the triangular matrix recovers $`\mathrm{ch}\,P`$ and expresses it as $`(\mathrm{ch}\,S)\,Y`$, where $Y$ is a virtual rational character.

For any projective $NT$-module $Q$ whose character is of this form, say $`(\mathrm{ch}\,S)\,Z`$, we get
```math
\mathrm{ch}\,\mathrm{Hom}_N(k,Q)=\Phi(Z).
```
In fact a virtual rational module of character $Z$ gives, upon tensoring with $S$, a virtual projective with the same character as $Q$. Projective characters are independent over the group ring of $pX$: after division by $`\mathrm{ch}\,S`$ this follows from independence of the restricted simple characters over that ring. For the latter, one can restrict first to the Weyl-invariant coefficients in the application here and use Steinberg's tensor product theorem. For general coefficients, multiply a supposed relation by sufficiently general monomials and average over the Weyl group. The resulting invariant relations force every coefficient to vanish, by choosing the monomial so the Weyl translates of the finite supports are disjoint. The Hom formula now follows from tensor adjunction.

A rational invariant form on $W_\lambda$ has symmetry sign $\epsilon$, since the sign of an irreducible self-dual module is the value of its central character at $2\rho^\vee(-1)$. Equivalently pair the highest and lowest lines using a representative of opposition whose square is this central element. On $S$ the sign is positive, and $\delta-\lambda$ has the same central character as $\lambda$. The $NT$-summand $P$ of $W_\lambda$ occurs once even over $N$. Restriction of the form is nondegenerate there. A radical of that restriction would meet the socle $L$, but the pairing of this socle with every other summand vanishes since no other summand has head $L$.

Write $A=\mathrm{End}_N(P)$ and let $A^-$ be the skew-adjoint subspace. By the form the latter corresponds to the $N$-invariants of $\bigwedge^2P$ for $\epsilon=1$ and of $\mathrm{Sym}^2P$ for $\epsilon=-1$. These modules are $N$-projective as direct summands of the tensor square. Their characters are divisible by $`\mathrm{ch}\,S`$ in the rational character ring. To see this directly, the second Adams operation $\psi^2$ doubles every weight, and
```math
\frac{\psi^2(\mathrm{ch}\,S)}{\mathrm{ch}\,S}
=\prod_{\alpha>0} e^{(p-1)\alpha/2}
                 \frac{1+e^{-p\alpha}}{1+e^{-\alpha}}
```
is an integral Laurent polynomial because $p$ is odd. Reducing the numerator of the square character modulo two after division is legitimate, since group rings of free abelian groups over the field of two elements are domains. We obtain the untwisted character formula
```math
\mathrm{ch}\,A^-=\frac12\Phi\left[
 (\mathrm{ch}\,S)\,Y^2-\epsilon
 \frac{\psi^2(\mathrm{ch}\,S)}{\mathrm{ch}\,S}\,\psi^2(Y)
\right].
```
For the first term $`\Phi((\mathrm{ch}\,S)Y^2)`$ one may equivalently retain the weights of $Y^2$ divisible by $p$ and divide them by $p$, by [Frobenius contraction](https://arxiv.org/pdf/1707.00960#page=4). One can also multiply the numerator of the Steinberg character by $Y^2$ and select the regular dominant exponents divisible by $p$. The Steinberg numerator is the Weyl denominator with all weights multiplied by $p$, so the two rules agree.

## Normalizing the section

Take the orthogonal complement of $P$ in $W_\lambda$ and let $f_g$ be the orthogonal projection of $g|_P$ onto $P$. Then $f_g$ intertwines the action of $N$ with its conjugate. On the socle it gives the prescribed $G$-action on $L$ since the isotypic socle of type $L$ in $W_\lambda$ is a single copy. In particular $f_g$ is invertible. The adjoint $f_g^\dagger$ equals $f_{g^{-1}}$, so $f_g^\dagger f_g$ belongs to $1+J$, with $J$ the radical of $A$. Choose $p^a$ at least the nilpotence index of $J$. The regular map
```math
s(g)=f_g(f_g^\dagger f_g)^{(p^a-1)/2}
```
acts by isometries and still induces the given action on the socle. On $T$ it is the prescribed torus action. Projection intertwines the full group scheme $N$, so $s(ngm)=n s(g)m$ for $n,m\in N$. These identities of maps hold on all algebra points. In particular the conjugation action on $A$ commutes with the adjoint.

The defect $s(g)s(h)s(gh)^{-1}$ is an isometry in $1+J$ centralizing $N$, so descends in both variables to $H$. Filter this isometry group by its intersections with $1+J^d$. On the $d$-th quotient the map $1+x\mapsto x\bmod J^{d+1}$ identifies it with the skew part of $J^d/J^{d+1}$. Indeed take a linear skew lift $x$ of a skew class and use the Cayley transform $(1+x/2)(1-x/2)^{-1}$. Conjugation by $s$ makes the quotient a rational $H$-module, independent of the earlier corrections since commutators with $1+J$ land in the next step. The sum of their characters is the untwisted character above, since $A/J=k$ is fixed by adjoint.

If every simple constituent $B$ of this character has $\mathrm H^2(H,B)=0$, then $P$ lifts. Indeed, starting with $d=1$, a defect in the $d$-th group gives a regular two-cocycle on $H$ modulo the next group. Its cohomology class vanishes by the criterion and the long exact sequences. Lift a normalized correcting one-cochain by the Cayley transform just described and multiply $s$ on the left by the inflated correction. This preserves both $N$ actions, the form and the socle, and puts the defect into the next group. The filtration terminates. Compare the general unipotent obstruction method in §§2–3 of <https://arxiv.org/pdf/1506.06115#page=5>.

## Screening the relevant simple factors

It suffices to check simple constituents $L(\nu)$ in the principal linkage class. For $\nu=0$ second cohomology is zero. For $\nu\ne0$ the costandard sequence with quotient $\nabla(\nu)/L(\nu)$ identifies $\mathrm H^2(H,L(\nu))$ with the first cohomology of that quotient, since costandard modules have vanishing higher cohomology. Likewise for a nonzero $\eta$, first cohomology of $L(\eta)$ can be nonzero only if $\nabla(\eta)$ has a trivial constituent. Thus a necessary condition on $\nu$ for an obstruction is a chain
```math
0 < \eta < \nu,\qquad
[\nabla(\nu):L(\eta)]>0,\qquad [\nabla(\eta):k]>0 .
```
The inequalities are strict in dominance order. A chain alone proves neither nonvanishing nor an obstruction to a lift.
