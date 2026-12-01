# Erdős #132: a compact core in a real quadratic extension

**Partial asymptotic theorem, not a resolution or a reservation.** The [Erdős–Pach conjecture](https://www.erdosproblems.com/latex/132) asks whether every planar set of at least five points determines a positive subdiameter distance appearing in at most as many unordered pairs as there are points. See [Pach's exact statement](https://ems.press/content/serial-article-files/53597#page=69) and [Clemen–Dumitrescu–Liu](https://arxiv.org/html/2505.04283v5).

Let $K=\mathbb Q(i\sqrt3)$ and let $E$ be the Eisenstein integer lattice. Fix $C>0$ and $s_0>1/\sqrt3$. For all sufficiently large $N$, the conjecture holds for $N$-point sets $P$ with the following properties after a similarity:

- $P$ is contained in $K+\sqrt d K$, for any squarefree integer $d>1$ (not necessarily fixed).
- The entire rational core $S=P\cap K$ is a subset of $E$, with diameter at most $C\sqrt N$ and size at least $s_0N$.
- At least one point lies outside $K$.

In fact, when the core density exceeds $\sqrt2-1$ by a fixed margin, a hypothetical counterexample must already have its outsiders on one norm shell in their radical coefficients, with their rational components in a bounded number of compact commensurable lattice patches. The main additional argument is that off-shell outsider edges can pollute a chosen pinned cross spectrum only subquadratically. This repairs the quadratic-coefficient obstruction in the [preceding one-shell count](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7308368718) for compact cores. The preceding [real-conjugation test](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7308569463) is not needed here, so the theorem applies even if the two embeddings have the same diameter label.

## 1. Reflection axes from a crowded palette

Use squared lengths throughout. Write $m=|S|$, $k=N-m$, and let $L=\sqrt N$. Translate by a lattice site so that $S$ is within distance $CL$ of the origin. Write an outsider uniquely as $p=A_p+\sqrt d B_p$ with $A_p,B_p\in K$, $B_p\ne0$. Its squared distances to $x\in S$ are
```math
\|x-A_p\|^2+d\|B_p\|^2-2\sqrt d\,\langle x-A_p,B_p\rangle .
```
Euclidean dot products of elements of $K$ are rational. Each residue coefficient fixes a line of possible $x$, and on that line a fixed actual length has at most two preimages. The zero coefficient excludes only $O(L)$ points, by lattice separation. In particular the pinned irrational palette $H_p$ has size at least $(m-O(L))/2$.

A duplicate pinned label comes from two points reflected across the line $\ell_p=A_p+\mathbb R B_p$. Indeed, equality of the irrational coefficients makes their horizontal coordinates relative to that axis equal, and equality of the rational parts makes their transverse coordinates equal in absolute value. Therefore $|H_p|\ge m-O(L)-|S\cap r_p(S)|/2$, where $r_p$ is reflection in $\ell_p$.

Suppose the diameter is the only rare length (positive multiplicity at most $N$), and pass along an unbounded hypothetical counterexample sequence with $m/N\to s\ge s_0$. The entire irrational palette has size at most $1+(mk+\binom{k}{2})/(N+1)=((1-s^2)/2+o(1))N$, since core-core edges are rational. Consequently every reflection has overlap at least $(s^2+2s-1-o(1))N$. This is positive by a fixed margin when $s>\sqrt2-1$.

In complex coordinates $r_p(z)=t\bar z+c$ with $t\in K$ a unit-modulus number, because $\ell_p$ has direction $B_p\in K$. Write $t=U/V$ in lowest terms in the Euclidean ring $E$; then $|U|=|V|$. The overlap, if nonempty, lies in a single translate of $UE$: subtract two reflected pairs, use $V\mid(\bar z-\bar z')$ for their preimages, and then the difference of their images is divisible by $U$. Separation bounds the overlap by $O((1+L/|U|)^2)$. Thus $|U|,|V|=O(1)$ and the possible axis directions lie in a fixed finite set. Constants can depend on $C$ and the density margin, not on the heights of outsiders or on $d$.

## 2. Two-pin overlap with unequal radical norms

Consider any two compact rational patches, each in a translate by an element of $K$ of a fixed lattice commensurable with $E$, with diameter $O(L)$. Let the pins be $A+\sqrt d B$ and $A'+\sqrt d B'$, respectively, with nonzero radical vectors in a fixed finite list of rational directions. Put $`M=\|B\|^2`$, $`M'=\|B'\|^2`$. If $M\ne M'$, their pinned irrational spectra overlap in only $O_\varepsilon(L^{3/2+\varepsilon})$ labels, uniformly in both pin positions and $d$.

To see this, compare a pair of equal labels. Equality of the radical coefficients gives a common longitudinal parameter $z=\langle x-A,B\rangle=\langle x'-A',B'\rangle$. There are $O(L)$ first-patch longitudinal coordinates because the direction is rational relative to its lattice. For each of them the second-patch longitudinal coordinate is determined. Write $y,y'$ for the signed perpendicular Euclidean coordinates of $x-A,x'-A'$ in their respective frames. Equality of the rational parts now gives
```math
y^2-{y'}^2=(1/M'-1/M)z^2+d(M'-M).
```
The right side is a nonconstant quadratic in $z$. The perpendicular coordinates on each lattice are arithmetic progressions with fixed nonzero step sizes, restricted to $O(L)$ consecutive integer positions, up to a translation. For every nonzero right side the equation, in those two integer indices, defines an absolutely irreducible conic: after an invertible affine change its left side is the product of two independent linear variables. [Bombieri–Pila, Theorem 5](https://people.maths.ox.ac.uk/pila/Ovals.pdf) bounds its integral points in the resulting box by $O_\varepsilon(L^{1/2+\varepsilon})$ uniformly over the conic's coefficients. For at most two zero slices, the two-line union has $O(L)$ pairs. This proves the asserted overlap bound. This step counts coincidences of actual squared lengths, not just residues.

## 3. All outsiders lie on a shell, and their rational parts cluster

For any outsiders $p,q$, the lower bounds on their pinned palettes and the global budget imply
```math
|H_p\cap H_q|\ge(s-(1-s^2)/2-o(1))N.
```
The coefficient is positive for $s>\sqrt2-1$. Their directions are in the fixed list from Section 1, so Section 2 with $\varepsilon<1/2$ forces all $`\|B_p\|^2`$ equal to a single value $M$. There are only a bounded number of possible $B_p$, by the finite list of axis directions and the common radius.

Fix one outsider $p$. For any $q$ choose a common pinned label with witnesses $x,x'\in S$. Equality of dot products with $B_p,B_q$ and equality of norms of $x-A_p,x'-A_q$ imply
```math
x'-A_q=U(x-A_p)
```
for one of the two orthogonal maps $U$ taking $B_p$ to $B_q$. These maps form a fixed finite list: the directions are in a fixed finite set, and the lengths are equal. They preserve $K$ (in complex notation they are multiplication by $B_q/B_p$ or multiplication by $B_q/\overline{B_p}$ after conjugation). Thus $A_q-U A_p=x'-Ux$ is in the disk of radius $2CL$ and in the lattice $E+UE$, commensurable with $E$. This places all rational parts in boundedly many compact lattice patches, split by coefficient and map. Assign each to one such patch if several work. This controls the relative locations of the rational parts without any bound on the reference outsider's height.

## 4. Bounding polluted pairs in a pinned palette

Keep the fixed spectrum $H_p$. Consider an edge from an outsider $q$ to a patch of outsiders with radical vector $B'$ and rational parts in one of the just constructed compact lattice patches. Its labels are distances from the pin $A_q+\sqrt d(B_q-B')$ to those rational parts. If $B_q=B'$ they are rational. If $`\|B_q-B'\|^2\ne M`$ and $B_q\ne B'$, Section 2 bounds the overlap with $H_p$ by $O_\varepsilon(L^{3/2+\varepsilon})$. The available nonzero difference directions again come from a finite list: all $B_q/\sqrt M$ belong to a fixed finite list of signed unit directions, and differences have fixed directions. Each matching label comes from at most two edges per pin per patch, by the line-and-circle argument in Section 1. Summing over all pins and the bounded number of patches gives $O_\varepsilon(NL^{3/2+\varepsilon})=o(N^2)$ eligible off-shell outsider edges.

For the remaining edges, $`\|B_q-B'\|^2=M`$ means the coefficient vectors have angular difference $\pm\pi/3$ on their circle of radius $\sqrt M$. Their graph on coefficient classes is an induced subgraph of a union of six-cycles, hence bipartite. For weights equal to class populations, the number of edges between points in eligible class pairs is at most $\lfloor k^2/4\rfloor$. Therefore total edges contributing to $H_p$ are at most $mk+k^2/4+o(N^2)$. If every label but possibly the diameter is rich, the lower bound is $(|H_p|-1)(N+1)\ge(s/2-o(1))N^2$. The difference of the leading coefficients is $(3s^2-1)/4>0$. This contradiction proves the partial theorem.

## Scope and checks

- Quadratic coefficients really do allow occasional off-shell collisions. For the norm $x^2+3y^2$ in rational coordinates, the two displacements $(-7+7\sqrt2,0)$ and $(5-5\sqrt2,4-2\sqrt2)$ have the same squared length but different radical-vector norms. The argument above bounds, rather than forbids, such collisions.
- [Exact diagnostic](132-quadratic-shell.mjs): 24,239 label coincidences over 240 pin models, with 2,574 unequal-norm coincidences. Includes large rational translations, an off-shell collision and a separate exceptional zero-slice example over $\mathbb Q(\sqrt3)$.
- The indexed [catalogue and discussion](https://www.erdosproblems.com/forum/thread/132), [Erdős–Fishburn Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), Pach's restatement and the current multiplicity paper were checked for scope; the live discussion was not readable via the web tool. This is a bounded check for this particular reduction, not the repository's completed target eligibility audit.
- The proof does not extract a compact core from arbitrary point sets, treat lower core densities, or resolve the exact conjecture. No independent review or Lean verification.
