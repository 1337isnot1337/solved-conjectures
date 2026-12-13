# The sharp signed prime threshold on all Salem division lines

Fix $`0<u\le(\ln2)/2`$ and a prime integer $`\ell`$. At width $`m`$ give each high-order $`x\in\mathbb F_p^\times`$ with $`K_m(x)<e^{um}`$ weight $`\#\{y\in\mathbb F_p:y^\ell=x\}-1`$, where $`K_m`$ counts the binary subset sums of the first $`m`$ powers. For $`\ell=2`$ this is the ordinary Legendre symbol. Use $`{\rm ord}(x^2)>p^{1/3}`$ and take the dyadic prime mean with the width fixed first.

At each fixed width, factor the nonzero word differences over the rationals and retain the nontorsion minimal polynomials whose roots are on division lines of Salem numbers or their conjugates. These lines allow arbitrary nonzero rational powers and multiplication by roots of unity. Take the signed prime mean over the reductions of those candidates that satisfy the binary-support deficit. This restricts a finite set of algebraic labels before reduction and counts each polynomial with its prescribed mean weight, even if several lines contain its roots. Write it as $`D^{\rm Sal}_{m,\ell}(u)`$. Then

```math
 \begin{aligned}
 D^{\rm Sal}_{m,\ell}(u)=0\text{ for all }m
 &\quad\Longleftrightarrow\quad
               \text{every Salem number is at least }e^{u/\ell},
 \\ D^{\rm Sal}_{m,\ell}(u)>0\text{ for some }m
 &\quad\Longleftrightarrow\quad
               \liminf_{m\to\infty}D^{\rm Sal}_{m,\ell}(u)/m>0.
 \end{aligned}                                                               \tag{1}
```

In particular a positive quadratic contribution at even one width at $`u=(\ln2)/4`$ from these lines requires an actual Salem number below $`2^{1/8}=1.0905077\ldots`$. Taking $`u=2\ln\tau`$ at Lehmer’s degree-ten number $`\tau=1.176280818\ldots<2^{1/4}`$ gives another exact test. The restricted quadratic mean is positive at some width precisely when there is a Salem number strictly smaller than $`\tau`$. Each line above the threshold has zero *global* signed contribution on its own. The existence of a positive lower bound across all Salem numbers is open. The other algebraic units in the unrestricted prime-field statistic form a further open part. [Signed prime mean and its characteristic-zero interpretation](quadratic-residues-among-slow-binary-multipliers.md)

## Extracting the radical without losing the root in its own field

Let $`\lambda>1`$ be the primitive positive generator on a Salem line, in the fixed real embedding. Put $`K=\mathbb Q(\lambda)`$. Every nonzero power of $`\lambda`$ generates $`K`$ since no two distinct conjugates have a torsion quotient. An automorphism taking one of them to the unique root of largest modulus would take the other to a different root of the same modulus. The positive $`K`$-units on its division line are the integral powers of $`\lambda`$. To obtain the generator from any given Salem number, take the primitive generator on its line in the free part of the unit group of its real embedded number field. Give it the sign and orientation making it greater than one. A positive power is the original Salem number, so this unit generates the same field. Exactly one conjugate has modulus above one, exactly one has modulus below one, and a remaining conjugate on the unit circle is paired with its inverse by complex conjugation. The minimal polynomial is therefore reciprocal, and the unit is again Salem. In particular there is no need to prescribe a degree, a signature in advance, or a Frobenius class that detects nonsquares.

For a candidate base $`z`$ the mean weight is the number of irreducible factors of $`T^\ell-z`$ over $`\mathbb Q(z)`$ minus one. This is a nonnegative integer. A positive value implies $`z=b^\ell`$ for some $`b\in\mathbb Q(z)`$. Indeed a proper irreducible factor gives a radical of degree coprime to $`\ell`$, and its norm gives an $`\ell`$-th root in the base field by Bézout. The converse follows from the linear factor. Thus $`b`$ is a unit on the same line and $`\mathbb Q(b)=\mathbb Q(z)`$.

Use $`A=K(\mu_\infty)`$. A positive power of each of $`z,b`$ is a nonzero power of $`\lambda`$, after clearing torsion. The group on either radical over $`A`$ acts faithfully by multiplication by roots of unity. The extensions $`A(z)=A(b)`$ have the same degree $`k`$. Hence $`v=b^k`$ and $`w=z^k=v^\ell`$ belong to $`A`$. The extension $`\mathbb Q(b)/\mathbb Q(v)`$ has degree at most $`k`$ by its binomial, and at least $`k`$ by extension of scalars to $`A`$. The identical argument applies to $`z,w`$. Since $`\mathbb Q(w)\subseteq\mathbb Q(v)`$, this proves

```math
        \mathbb Q(v)=\mathbb Q(w),\qquad
        [\mathbb Q(z):\mathbb Q(w)]=k,\qquad w=v^\ell.                    \tag{2}
```

In particular the condition of being an $`\ell`$-th power in one's own field survives removal of this radical. Put $`g(z)=\lim_j(\ln K_j(z))/j`$, which exists and equals the infimum by subadditivity. The first $`k`$ powers of $`z`$ are independent over $`\mathbb Q(w)`$. Splitting positions modulo $`k`$ gives an exact product of the $`k`$ block counts at $`w`$, so $`g(z)=g(w)`$.

## Bounding the reduced rate in one complex embedding

The extension $`A/K`$ is abelian, and complex conjugation $`c`$ fixes $`K`$. Every $`\sigma\in{\rm Gal}(A/K)`$ sends $`v`$ to $`\xi v`$ for a root of unity $`\xi`$. Since $`c\sigma=\sigma c`$, the positive unit $`v\bar v`$ is fixed under the entire group. It lies in $`K`$ and on the original line, so $`|v|^2=\lambda^s`$ for some nonzero integer $`s`$. Replacing the bases by their inverses if necessary gives $`s>0`$. This replacement leaves each binary support cardinality unchanged by reversal of the positions.

For any complex $`w`$ with $`R=|w|>1`$, $`g(w)\ge\min(\ln R,\ln2)`$. If the two first-level pieces of the planar binary attractor are disjoint, all words give distinct sums. Otherwise the attractor is connected and its projection onto a diameter is an interval covered by at most $`K_j(w)`$ pieces of relative diameter $`R^{-j}`$.

For nonreal $`w`$ one has the stronger inequality

```math
             g(w)\ge\min\{2\ln |w|,(\ln2)/2\}.
```

To prove it assume $`g(w)<(\ln2)/2`$. Words using only even positions give $`g(w^2)\le2g(w)<\ln2`$, so there is a finite binary collision at $`w^2`$. Let $`F`$ be the binary attractor with contraction $`w^{-2}`$ and digits zero and one. Reversing that collision and deleting common initial digits gives an intersection of its two first pieces. All pairs of siblings then intersect at every depth. The binary coding criterion gives a path in $`F`$ from zero to one. The ordinary attractor at $`w^{-1}`$ is $`F+w^{-1}F`$. If $`\gamma`$ is the path just obtained, the sum $`\gamma(s)+w^{-1}\gamma(t)`$ modulo $`\mathbb Z+w^{-1}\mathbb Z`$ defines a map from the parameter torus to the plane modulo this lattice. Its action on the two generators is the identity in the displayed basis. Its degree is one, so it is onto. The ordinary attractor thus has positive area. Its level-$`j`$ cover contains $`K_j(w)`$ translates of itself scaled in area by $`|w|^{-2j}`$. Comparing areas gives $`K_j(w)\ge |w|^{2j}`$ as required. [Hare and Sidorov, Lemma 1.7 and the path construction](https://arxiv.org/pdf/1506.08714#page=3)

Write $`H=\ln\lambda`$. Here $`R=\lambda^{\ell s/2}`$. If $`s\ge2`$, the scalar bound gives $`g(w)\ge\min(\ell H,\ln2)`$. When $`s=1`$ and $`w`$ is nonreal, the area argument gives $`g(w)\ge\min(\ell H,(\ln2)/2)`$.

It remains to consider real $`w`$ at $`s=1`$. If $`\ell=2`$, then $`w=\pm\lambda`$. By (2) the root $`v`$ belongs to $`K`$, contrary to primitivity since $`|v|=\sqrt\lambda`$. For odd $`\ell`$, $`w=\pm\lambda^{\ell/2}`$ has degree two over $`\mathbb Q(w^2)=K`$, since $`\sqrt\lambda\notin K`$. Splitting even and odd positions yields $`g(w)=g(w^2)=g(\lambda^\ell)`$. This last rate is $`\min(\ell H,\ln2)`$ by the scalar lower bound, the alphabet ceiling and the conjugate-box upper bound for a Salem number. Combining the cases proves

```math
        g(z)\ge\min\{\ell\ln\lambda,(\ln2)/2\}
        \qquad\text{whenever }z\in\mathbb Q(z)^{\times\ell}
                 \text{ on this line}.                                    \tag{3}
```

If $`\ell H\le(\ln2)/2`$, the infimum among those $`z`$ is exactly $`\ell H`$. Equality of rates is attained at $`z=\lambda^\ell`$. In particular a deficient representative in (1) requires $`\ell H<u`$, strictly even at $`u=(\ln2)/2`$.

For the converse suppose $`\ell H<u`$. Fix $`L`$ such that $`K_j(\lambda^\ell)<e^{uj}`$ for every $`j\ge L`$. Each $`t`$-th root $`z`$ of $`\lambda^\ell`$ for $`t\le m/L`$ coprime to $`\ell`$ qualifies, by splitting indices modulo $`t`$. It is an $`\ell`$-th power in its own field by Bézout, since $`\mathbb Q(z)`$ contains $`\mathbb Q(\lambda^\ell)=K`$. Distinct $`t`$ give distinct minimal polynomials by their distinct absolute logarithmic Weil heights. This proves the linear alternative and (1).
