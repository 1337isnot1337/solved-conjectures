# Two rotated triangular grains with a shared site have few common diameter directions

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the [lattice-boundary obstruction](lattice-boundary-rigidity-obstruction.md) beyond commensurate orientations. It imposes a shared-origin condition, and does not show that arbitrary exact optimizers have such grains.

**Arithmetic lemma.** Let $`D\ge1`$, fix $`C>0`$, and take two copies of the unit triangular lattice through a common origin, with arbitrary relative angle. Among differences from a point of the first lattice to a point of the second, both of modulus at most $`CD`$ about the origin, the number of distinct displacement vectors of length exactly $`D`$ is $`O_{C,\epsilon}(D^\epsilon)`$ for every $`\epsilon>0`$, uniformly over the relative angle. The copies need not be commensurate.

## Case 1: every pair has the same coefficient triple

After rotating the first grain, let $`\mathcal E=\mathbb Z[(1+\sqrt{-3})/2]`$, the Eisenstein integer lattice, and write the two vectors as $`z,\zeta w`$ with $`z,w\in\mathcal E`$ and $`\zeta=e^{i\theta}`$. Reflections of the grain are included since $`\overline{\mathcal E}=\mathcal E`$. Define $`u=\cos\theta`$, $`v=\sqrt3\sin\theta`$, and write $`z\overline w=(r+s\sqrt{-3})/2`$ with $`r,s\in\mathbb Z`$. The length equation is
```math
     D^2=S-r u-s v,\qquad S=|z|^2+|w|^2\in\mathbb Z.
```
All three coefficients $`S,r,s`$ are $`O_C(D^2)`$.

If every pair realizing this length has the same $`S,r,s`$, then the product $`z\overline w`$ and the sum of the two norms are fixed. The two individual norms are roots of the monic quadratic with their sum $`S`$ and product $`|z\overline w|^2`$. If the product is nonzero, there are at most two assignments of these norms, $`z`$ has $`O_{C,\epsilon}(D^\epsilon)`$ choices of any fixed norm by the preceding uniform circle lemma on $`\mathcal E`$, and $`w`$ is then uniquely determined. If the product is zero, at least one of $`z,w`$ is zero, and the other has fixed norm $`S`$. This proves the bound in both cases.

## Case 2: two triples differ

Subtract two length identities with different coefficient triples. This gives an integer relation
```math
       a u+b v=c,\qquad H=a^2+3b^2>0,\qquad a,b,c=O_C(D^2).
```
The two difference coefficients $`a,b`$ cannot both be zero because equal length would then also force $`c=0`$. The relation and $`u^2+v^2/3=1`$ imply $`c^2\le H`$. Solving for the unit-circle point shows that, with a common choice of sign and with $`\Delta=3(H-c^2)\ge0`$,
```math
 H u=a c\mp b\sqrt\Delta,\qquad H v=3bc\pm a\sqrt\Delta .
```
Thus $`L=\mathbb Q(\sqrt\Delta,\sqrt{-3})`$ contains $`\zeta=u+(\sqrt{-3}/3)v`$, has degree at most four, and contains $`3H\zeta`$ as an algebraic integer. If $`\Delta=0`$ or a square we just use the degree-two field. Complex conjugation preserves this field, commutes with its embeddings, and for every embedding the image of $`\zeta`$ has modulus one; this follows from $`\zeta\bar\zeta=1`$ and from the reality of the images of $`\sqrt\Delta`$.

For a displacement $`\beta=z-\zeta w`$ of length $`D`$, put $`\gamma=3H\beta`$. These are nonzero algebraic integers in $`L`$; their products $`\gamma\bar\gamma=(3HD)^2`$ are all equal as elements of $`L`$, since the displayed equality holds in the given embedding and that embedding is injective. Hence the $`\gamma`$'s have a common absolute norm $`N=|N_{L/\mathbb Q}(\gamma)|\in\mathbb Z_{>0}`$. At each embedding $`|\gamma|\le6HCD`$, so $`N\le(6HCD)^4`$ (or use exponent $`[L:\mathbb Q]`$ when it is smaller), a polynomial bound in $`D`$.

The number of integral ideals of norm $`N`$ in a degree-at-most-four number field is at most $`\tau(N)^4`$: for each rational prime $`p^e\|N`$ choose the exponent of at most four prime ideals above $`p`$, each at most $`e`$, and impose the residue-degree norm relation. Each such principal ideal can contain only a bounded number of our generators. If two generate the same ideal their ratio $`\xi`$ is a unit with $`\xi\bar\xi=1`$. All its conjugates therefore have modulus one. To see directly that there are only boundedly many such elements of degree at most four, the coefficients of their monic minimal polynomials are bounded by the binomial coefficients in each degree, using elementary symmetric expressions in those conjugates. There are finitely many such integer polynomials and finitely many roots of each. This argument bounds the count uniformly in $`L`$. Thus $`\#\gamma\ll\tau(N)^4\ll_{C,\epsilon}D^\epsilon`$ for every $`\epsilon>0`$. The map from physical displacements to $`\gamma`$'s is injective, completing the proof.

## Consequence for an optimizing hull

Suppose the hull vertices of an exact diameter optimizer, other than $`b`$ exceptions, can be assigned to $`k`$ unit triangular grains, which are translated and rotated triangular lattices. Assume every two distinct such grains have an actual common lattice site within $`CD`$ of the covered vertices in both grains. It suffices, for example, that each pair of grains shares a packing site. No basis or common orientation of the grains is needed.

At a finite-multiplicity order, every hull vertex is a diameter endpoint. For an edge between two grains, use their common site as origin and the arithmetic lemma above. A diameter edge within one grain has displacement on that lattice and is covered by the uniform circle bound. Different diameter edges cannot be parallel, so counts of distinct oriented displacements bound the number of edges for each assigned grain pair. Each exceptional hull vertex has $`O_\epsilon(kD^\epsilon)`$ diameter neighbors in the grains by the uniform circle bound with arbitrary center. Consequently $`m-b\ll_{C,\epsilon}(k^2+kb)D^\epsilon`$. In particular $`k\le D^{1/4-\delta}`$ and $`kb\le D^{1/2-\delta}`$, for fixed $`\delta>0`$, force infinite multiplicity at sufficiently large optimizing orders since $`m\gg\sqrt D`$.

For contact patches of unit triangles with no shared sites between certain grain pairs, the present lemma provides no bound on cross-grain diameter directions. In that situation the displacement contains an independent translation parameter; the single unit-circle algebraic relation used here no longer follows from simply subtracting two squared lengths.
