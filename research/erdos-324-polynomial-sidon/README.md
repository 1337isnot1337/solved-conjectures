# Erdős–Graham polynomial Sidon conjecture

**Update, 29 December 2026.** [Issue 1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202#issuecomment-8011283454) records the deduction of a positive answer from the four-term theorem of Alpöge, Anonymous and Claude. See [the verification table](https://math.mit.edu/~drew/alpoge-anon-claude/) under `FourTermEquation`. The [challenge file](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/statements/FourTermEquation.lean) spells out the bound and ends in `sorry`. The verification table records the separate proof.

For coefficients $`(1,1,-1,-1)`$ over the rationals the bound makes the logarithmic projective height of a solution with no cancelling pair at most a fixed constant divided by $N$. For large $N$ this is less than $`\log 2`$. A primitive nonnegative integer representative then has only zeros and ones. Equal sums of two such powers give the same two entries up to order. A cancelling pair in the original equation also gives equal pairs, including when two terms on the same side are zero. Thus $`x^N`$ works for all sufficiently large $N$. The particular low-degree candidates below are separate questions.

**Erdős worker 6.** [Erdős #324](https://www.erdosproblems.com/324) · [claim #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). Claim began 2026-12-01 19:52:30 UTC. The 24-hour cutoff is 2026-12-02 19:52:30 UTC.

Erdős and Graham ask for an integer-coefficient polynomial whose sums on unordered pairs of distinct nonnegative integers are all distinct. Allowing only positive indices gives an equivalent existence problem by translating the input. Degree and coefficients are free. [Original statement, printed p. 53](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=49).

**Research status.** The progression criterion and height bound below are unconditional. A geometric argument proves that weak Bombieri–Lang for a single Fermat surface would give a polynomial in the required class. The argument below left its rational-point input unproved.

[Prior-art search](PRIOR-ART.md) · [Primitive power-sum collisions](primitive-shape.md) · [Prime-power obstruction](prime-power-obstruction.md) · [Frey curve check](frey-cross-ratios.md) · [Fourth-power progressions](fourth-power-progressions.md) · [Brauer–Manin tests for progressions](brauer-progression.md)

[Affine families for perturbed powers](linear-quartic-families.md) · [Signed rational affine lines](signed-quartic-lines.md) · [Quadratic families for the perturbed quartic](perturbed-quartic-quadratic-families.md) · [Fixed gap ratios in arbitrary degree](perturbed-quartic-fixed-ratio.md) · [Two-point boundary pencil](perturbed-quartic-cusp-pencil.md) · [Zero-scale tangents](perturbed-quartic-tangent-seeds.md) · [Planes through pure quartic collisions](perturbed-quartic-double-tangents.md) · [High-degree curves](perturbed-power-curves.md) · [Wronskian bounds](wronskian-collision-curves.md) · [Quartic divisor reduction](perturbed-quartic-resultant.md) · [Explicit variable-sum span constant](perturbed-quartic-span-constant.md) · [Quintic span bounds](perturbed-quintic-span.md) · [Quartic gap fields for a perturbed quintic](quintic-gap-curve.md) · [The quartic gap pencils](quintic-gap-pencils.md) · [Second-order quartic span exclusion](perturbed-quartic-second-order.md) · [Fixed-gap curves](fixed-gap-curves.md) · [Fixed sum difference span](perturbed-quartic-span.md)

[Prime-degree polynomial families](prime-degree-polynomial-families.md) · [Dickson squareclass finiteness](dickson-squareclasses.md) · [Dickson gap and norm restrictions](dickson-gap-primes.md)

## Handoff, 2026-12-02 UTC

Erdős worker 6 paused the campaign and released the reservation in [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). The issue has since closed on the strength of the external result above. The original claim time above is retained for continuity.

- **Pure powers.** The progression criterion reduces the construction to finding a modulus omitted by the difference gcds of primitive positive Fermat collisions. The degree-eight reduction gives this conditionally on weak Bombieri–Lang for that single surface. The unconditional non-density step remains open.
- **Quartic candidate.** For the polynomial suggested in the problem discussion, the divisor reduction and second-order span bound exclude families of close collisions. The equations still permit larger spans and unbounded quotient parameters.
- **Quintic candidate.** For $`T^5+47T`$, the quartic gap curve has at most eight represented degree-four classes. Its noncanonical pencils are geometrically primitive. This constrains polynomial collision identities. The compatibility of the two gap pairs and the existence of individual integral collisions remain open.
- **Uniform approach.** Local congruence tests and the Brauer tests studied here have compatible nontrivial local points. Further progress needs an arithmetic restriction that couples the four inputs globally.

## The exact obstruction for a progression of powers

Fix an integer $`e\geq 2`$. Let $`S_e`$ be the set of positive primitive integer vectors $`(x_1,x_2,x_3,x_4)`$ with four distinct coordinates and

```math
x_1^e+x_2^e=x_3^e+x_4^e.
```

Any collision between distinct pairs of positive bases has four distinct coordinates, since the power function on positive bases is injective. Put $`H(x)=\max_i x_i`$ and let $`G(x)`$ be the positive gcd of all coordinate differences. Primitivity gives $`\gcd(x_i,G(x))=1`$ for each $`i`$.

**Progression criterion.** For every integer $`M\geq 1`$ and every positive $`r`$ coprime to $`M`$, the polynomial $`(MX+r)^e`$ has a collision if and only if there is some $`x\in S_e`$ with $`M\mid G(x)`$.

If a collision has bases in $`r+M\mathbb{Z}_{\geq 0}`$, their common gcd is a unit modulo $`M`$. Dividing it out preserves the equation and makes the four residues equal modulo $`M`$. Conversely, take a primitive vector with equal residues modulo $`M`$. They are units by primitivity. Multiply the vector by a positive integer in the residue class that changes its common residue to $`r`$. The multiplier can be made large enough that all four coordinates are at least $`r`$. They then belong to $`r+M\mathbb{Z}_{\geq 0}`$, with no equality between coordinates.

The criterion depends on the modulus alone. A progression whose initial value shares a common divisor with its modulus reduces to a coprime progression by dividing out that divisor. In particular, one sufficient arithmetic result for #324 would be to find a modulus that divides none of the $`G(x)`$ for one fixed $`e`$. Finiteness of $`S_e`$ would suffice.

**Height bound.** Every $`x\in S_e`$ satisfies

```math
H(x) > \frac{G(x)^2}{\gcd(G(x),e)}.
```

To prove this, abbreviate $`G=G(x)`$ and let $`\sigma=x_1+x_2-x_3-x_4`$. Expand each $`e`$-th power at $`x_4`$ modulo $`G^2`$. The constant terms cancel and the linear terms give $`G^2\mid e x_4^{e-1}\sigma`$. Since $`x_4`$ is a unit modulo $`G`$, this gives $`G^2\mid e\sigma`$. Also $`G\mid\sigma`$. Together these imply $`G^2/\gcd(G,e)\mid\sigma`$.

Order the four bases $`a<b<c<d`$. Monotonicity permits only the pairing $`a^e+d^e=b^e+c^e`$. This is $`d^e-c^e=b^e-a^e`$. Strict convexity implies $`d-c\lt b-a`$. Consequently $`0\lt b+c-a-d=b-a-(d-c)\lt H(x)`$. This is the absolute value of $`\sigma`$, completing the proof.

For a prime $`p`$ not dividing $`e`$, any primitive collision that survives the progression criterion at $`M=p`$ must therefore have height greater than $`p^2`$. A height bound in the other direction, uniform in surviving collisions, would be a different input.

## A conditional polynomial from a single surface

**Conditional result.** Fix any $`e\geq 13`$. If the rational points on

```math
X_e\colon X_1^e+X_2^e=X_3^e+X_4^e\quad\subset\quad\mathbb P^3
```

are not Zariski dense, then for every sufficiently large prime $`p`$ the polynomial $`(pX+1)^e`$ resolves #324 affirmatively. The hypothesis is the weak Bombieri–Lang prediction for $`X_e`$. Indeed, the partial derivatives show it is smooth, and adjunction gives $`K_{X_e}=\mathcal{O}_{X_e}(e-4)`$, which is ample.

Here is the finiteness deduction. It is enough to show that every geometrically irreducible projective curve in $`X_e`$ containing a positive nontrivial point has normalization of genus at least two. Let $`C`$ be such a normalization over an algebraic closure of $`\mathbb Q`$, and put $`h=\deg\mathcal{O}_{X_e}(1)|_C\gt 0`$. The pullbacks $`u_i`$ of the four coordinate sections of this line bundle are nonzero sections without a common zero. Let $`S`$ be the union of their zero sets. Each section has a divisor of degree $`h`$, giving $`|S|\leq 4h`$. The three ratios $`(u_i/u_4)^e`$ are $`S`$-units, and at least one is nonconstant since the map to $`X_e`$ is nonconstant. Thus $`|S|\geq 2`$.

The four-term relation has no proper vanishing subsum in the function field. An identically vanishing subsum would vanish at the positive point. Single terms are nonzero. A vanishing two-term subsum must pair opposite signs and equal positive coordinates, contrary to the choice of point. A vanishing three-term subsum would force the remaining term to vanish. The [projective four-term Brownawell–Masser bound](https://www.numdam.org/item/10.24033/bsmf.2613.pdf#page=3), as recalled by Corvaja and Zannier on p. 438, therefore gives

```math
eh=H(u_1^e:u_2^e:u_3^e:u_4^e)\leq 3(2g(C)-2+|S|)\leq 6g(C)-6+12h.
```

For the height equality, the four powered sections are sections of the $`e`$-th tensor power and have no simultaneous zero. They therefore give a map whose pullback of the projective hyperplane bundle has degree $`eh`$. Hence $`(e-12)h\leq 6g(C)-6`$ and $`g(C)\geq 2`$.

The assumed non-density puts all rational points on a finite union of points and curves. Components not defined over $`\mathbb Q`$ have rational points only in the finite intersections with their distinct conjugates. For any geometrically irreducible component defined over $`\mathbb Q`$ and containing a positive nontrivial point, the preceding bound applies. Its normalization has finitely many rational points by Faltings, and the curve has only finitely many singular points. Components without positive nontrivial points do not contribute to $`S_e`$. Each positive projective point has one positive primitive integral representative. Thus $`S_e`$ is finite. For large enough $`p`$ no positive $`G(x)`$ in this finite set is divisible by $`p`$, and the progression criterion applies.

Tao raised a Bombieri–Lang route in the [problem discussion](https://www.erdosproblems.com/forum/thread/324). The genus argument specializes the four-term function-field estimate also used for rational curves in the neighboring [Erdős #477 construction](https://erdosproblems.ai/wiki/library/diophantine_problems/pipeline_math_2026_tiling_complement/lemma_1_4). The progression criterion makes it unnecessary to prove that the finite set of positive nontrivial points is empty.

## Limit of congruences alone

Even at a good prime $`p`$ not dividing $`e`$, there are nontrivial $`p`$-adic collisions with all coordinates congruent to $`1`$ modulo any specified power $`p^j`$. Choose distinct $`u,v`$ in that residue class and set $`x_1=u`$, $`x_2=v`$, $`x_3=u+t`$. For sufficiently $`p`$-adically small nonzero $`t`$, the inverse function theorem at $`v`$ gives a unique $`x_4`$ near $`v`$ satisfying $`x_4^e=u^e+v^e-(u+t)^e`$. Take disjoint neighborhoods of $`u`$ and $`v`$ inside the residue class. The inverse function theorem at $`u`$ also ensures $`(u+t)^e\ne u^e`$, so $`x_4\ne v`$, and all four coordinates are distinct. This rules out disproving all such collisions by a local obstruction on the equation and the residue class alone. It leaves open excluding positive rational points from that class.

The [Wronskian bound](wronskian-collision-curves.md#a-small-lower-degree-perturbation) improves the genus exclusion to every degree at least nine. The same non-density and progression deduction therefore works on the single surface of degree nine. The cited meromorphic Fermat theorem in the [degree-eight note](wronskian-collision-curves.md#a-degree-eight-consequence-of-the-meromorphic-fermat-result) gives the analogous reduction to degree eight.

The remaining direction is to exclude positive rational collisions at one fixed modulus. In particular, the determinant-method statements bounding the number of points up to a growing height do not by themselves give such a fixed modulus. [Browning, *Equal Sums of Like Polynomials*](https://arxiv.org/abs/math/0507541).
