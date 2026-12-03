# A quantitative valuation obstruction for several orientation chains

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Theorem.** Fix any finite set of relative rotations $`\alpha_0=1,\alpha_1,\ldots,\alpha_{r}`$ of modulus one. For arbitrarily large $`D`$, an exact diameter-$`D`$ optimizer with finite multiplicity cannot have all its hull sides unit with directions in
```math
U=\{\alpha_j\zeta^\ell t^k:0\le j\le r,\ \ell,k\in\mathbb Z\}
```
up to an overall rotation. Here $`\zeta,t`$ are the fixed [single-chain generators](no-single-chain-unit-hull.md). This holds with no bound on the chain indices. More quantitatively, for any valuation extending the chain valuation, such a hull requires distinct equal-valued elements absolutely within $`12/D`$ radians in $`U`$ or $`UU`$, the set of products of two members of $`U`$. The nonidentity ratios of such elements with equal valuation belong to a finite set determined by the rotations and the valuation.

If $`\alpha_1,\ldots,\alpha_r`$ are algebraically independent over $`E=\mathbb Q(\sqrt{-3},\sqrt{-11})`$, the diameter cutoff can in fact be chosen uniformly, independent even of $`r`$. This last variant illustrates why dependencies between varying relative rotations matter; it is not a genericity assumption one can impose on a finite-multiplicity optimizer.

## 1. The local spacing criterion

Let $`F=E(\alpha_1,\ldots,\alpha_r)`$. It is stable under ordinary complex conjugation because the generators are on the unit circle. Choose a valuation $`\nu`$ of $`F`$ extending the chain valuation ($`\nu(t)=-1,\nu(2)=0`$); the value group can be any ordered abelian group with this copy of the integers. Existence follows from the [extension theorem for valuation rings](https://stacks.math.columbia.edu/tag/052L). A group-valued extension is all that is used here.

Suppose nonidentity ratios of two equal-valued elements in $`U`$, and of two equal-valued elements in $`UU`$, have angular distance from $`1`$ greater than $`12/D`$. We apply the [diameter sweep](diameter-step-and-s-unit-obstruction.md) after normalizing the hull: all oriented diameter vectors $`w_i`$ are in $`F`$ as sums along hull paths. Their angular gaps are $`\Delta_i\le2\arcsin(1/D)\le4/D`$ for $`D\ge2`$. The increments are either $`z=u_i`$ or $`z=u_i+v_i`$ with $`u_i,v_i\in U`$; in the single case use $`v_i=u_i`$ only for products. The two signed edge-event arguments, after subtracting 90 degrees, lie in the same open gap of length $`\Delta_i`$.

The proof by cyclic maxima in the [one-chain checkpoint](no-single-chain-unit-hull.md) needs just two consequences of spacing:
- A double increment of equal-valued terms must have $`u_i=v_i`$, as their arguments are within a gap. Thus in *every* transition $`-\nu(z)=\max(-\nu(u_i),-\nu(v_i))`$, by the strict ultrametric rule for unequal values and by $`\nu(2)=0`$ for the equal case.
- By equal length and unit signed steps, $`w_{i+1}=-u_iv_i\bar w_i`$. Put $`x_i=-\nu(w_i)`$ and $`V=\nu(D^2)`$, so $`\nu(\bar w_i)=V+x_i`$. If two successive transitions preserve $`x_i`$, the two products $`u_iv_i`$ have the same valuation. Their arguments differ by the strictly positive gap sum $`\Delta_i+\Delta_{i+1}\le8/D`$, contrary to product spacing.

There is therefore a maximal consecutive run of the maximum $`x_i`$ of length one or two, bounded by changing steps on both sides. In a changing step $`-\nu(z)=\max(x_i,x_{i+1})`$. The first consequence gives an actual signed unit edge at the maximum level in each bounding step. Their event angles are distinct, since the gaps are disjoint, but differ by at most three gaps, hence at most $`12/D`$. This contradicts the spacing in $`U`$. The argument uses neither the residue of any direction nor a size bound on its chain index.

## 2. Fixing the rotations leaves only finitely many relevant ratios

A ratio within either $`U`$ or $`UU`$ has the form $`\xi\zeta^\ell t^k`$, where $`\xi`$ is, respectively, one of the finitely many $`\alpha_i/\alpha_j`$ or $`\alpha_i\alpha_j/(\alpha_l\alpha_m)`$. If the ratio has valuation zero, for each fixed $`\xi`$ there is at most one integer $`k`$ (indeed it must equal $`\nu(\xi)`$ in the integer subgroup). The six choices of $`\ell\bmod6`$ are the only remaining freedom. Thus after discarding identity all the pertinent ratios are separated from angle zero by some positive $`\eta`$ depending on these fixed rotations and the chosen valuation. The result follows once $`D>12/\eta`$. This also describes the quantitative requirement when relative rotations are allowed to depend on $`D`$.

## 3. An independent family admits uniform spacing

When the $`\alpha_j`$ for $`j\ge1`$ are algebraically independent, choose real weights $`\lambda_j`$ for which $`1,\lambda_1,\ldots,\lambda_r`$ are rationally independent. For a nonzero polynomial in these rotations over $`E`$, set its valuation to the minimum over nonzero monomials with coefficient $`c_{\mathbf m}`$ of
```math
\nu_E(c_{\mathbf m})+\sum_j m_j\lambda_j .
```
The minimum comes from a unique monomial because the base valuations are integers. The product of the two minimizing monomials is the unique least term in a product, so no cancellation changes its value; the triangle inequality for sums is immediate. Extend to rational fractions by subtraction. This defines a valuation of $`F`$ extending the base one and taking $`\alpha_j`$ to $`\lambda_j`$.

A unit-valued ratio of the forms in Section 2 then has all relative rotation exponents zero and also $`k=0`$, by rational independence. It is a power of $`\zeta`$, so $`\eta=\pi/3`$ works in the spacing argument regardless of the number of independent rotations. The same proof applies to directions represented by monomials in such independent rotations rather than just single rotations.

## Where the argument stops

The classification of strict-jump unit ternary faces gives fixed spacing *within* each chain, but leaves the inter-chain rotations unknown. In particular it does not give one fixed finite set of relative poses across a counterexample sequence. Rotations may vary with $`n`$, and equal-valued cross-chain directions or products may approach each other at the $`1/D`$ scale. The near-coincidence statement identifies an obstruction that every such sequence has to realize, not a contradiction for that sequence. Nonunit hull sides and higher-arity faces are still outside the proof.
