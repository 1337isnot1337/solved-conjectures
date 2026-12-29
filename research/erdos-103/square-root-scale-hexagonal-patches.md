# Near-hexagonal patches up to the square-root diameter scale

**Related work.** [Mingyu Jeong, Theorem 8](https://hexagonmath.org/pdf/2612.00324v1#page=22) counts sites with nearly hexagonal neighborhoods at fixed tolerances. The scale here concerns the size of a single patch with a consistent choice of lattice coordinates.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This improves the [previous patch theorem](quantitative-hexagonal-interior-patches.md) from radius $`cD^{1/4}`$, placement error $`O(L^4/D)`$, to radius $`c\sqrt D`$, placement error $`O(L^2/D)`$. It remains approximate, with no exact contact conclusion.

**Theorem.** For absolute constants $`c,C>0`$, in a sufficiently large exact minimum-diameter unit-separated $`n`$-site set $`X`$ of diameter $`D`$, for every integer $`1\le L\le c\sqrt D`$ at least $`n/2`$ sites $`x`$ have a unit triangular lattice pose through $`x`$ with an injective sitewise correspondence on its radius-$`L`$ disk. Every label is within $`CL^2/D`$ of its site and every actual site of $`B(x,L-1)`$ is included. The pose is allowed to depend on $`x,L,X`$. Neither finite multiplicity nor a strict diameter jump is assumed.

## 1. A typical ball has small total deficit

Use the truncated Voronoi deficits $`\Delta_y\ge0`$ and bound $`\sum_{y\in X}\Delta_y=O(D)`$ from the previous patch theorem. For a small absolute cutoff, a site of deficit below the cutoff has six near-hexagonal star steps, with lengths in $`[1,1+O(\Delta_y)]`$ and angular errors $`O(\Delta_y)`$ from some local unit triangular star. Any sufficiently near-unit step at this site is one of its six star steps, by the same cap characterization. In particular if two such sites are joined by one star step and its length is sufficiently near one, the reverse step is in the other star. Comparing the orientations of the two stars modulo $`\pi/3`$ along their shared direction costs at most $`C(\Delta_y+\Delta_z)`$.

For $`x\in X`$ set $`A_x=\sum_{y\in X\cap B(x,200L)}\Delta_y`$. Any ball of radius $`200L`$ contains $`O(L^2)`$ sites by disjoint half-unit disks. Thus $`\sum_{x\in X}A_x=O(DL^2)`$, and $`D^2=O(n)`$ gives $`A_x\le C_0L^2/D`$ for at least $`n/2`$ sites. Fix such an $`x`$ and abbreviate $`A=A_x`$. Choose $`c`$ small so $`A`$ is below all absolute thresholds used below.

## 2. Initial labels by exact local commutation

Fix the nominal axes from the star at $`x`$. At all sites reached by star walks of length at most $`50L`$, every step is of length less than two, so the walks and their sites stay in $`B(x,200L)`$ and the small-deficit star lemma applies at each step. To compare the star orientation at a reached site with that at $`x`$, erase loops from the walk and sum the orientation costs along the resulting simple path. Each site occurs at most once, so the total cost is $`O(A)`$, independent of the number of steps. Hence each star at a reached site can be uniquely labeled by the six fixed nominal directions. The actual labeled step vector in direction $`e`$ is $`e+O(A)`$; call the step map $`S_e`$. Reverse edges have opposite labels.

For any two nominal step directions $`e,f`$, the endpoints of $`S_eS_f`$ and $`S_fS_e`$ from the same site differ by $`O(A)<1`$, so they agree by unit separation (where the two walks stay in the indicated range). The same comparison proves $`S_e S_f=S_{e+f}`$ if $`e+f`$ is a nominal unit direction. These are identities of endpoints, not merely closeness of positions.

Take the box of labels $`ia+jb`$, $`-4L\le i,j\le4L`$, for unit basis vectors $`a,b`$ at $`60^\circ`$. Define $`p_{ij}`$ by going in signed $`a`$ steps and then signed $`b`$ steps from $`x`$. All paths defining the labels have length at most $`8L`$. The commutation and reverse-step identities give the expected edges between rectangular nearest neighbors: for a new step, commute it past the $`b`$-part when necessary and cancel inverse steps. The same identities give the edges along the $`b-a`$ diagonals, by comparison to a two-step path through the same elementary cell. Only walks of length at most $`8L+2`$ are needed for these verifications.

The labels are injective before proving uniform positional closeness. Along a monotone rectangular path between two labels of index difference $`(m,n)`$, the sum of the actual steps differs from $`ma+nb`$ by at most $`C A(|m|+|n|)`$, while $`|ma+nb|\ge (|m|+|n|)/2`$. Thus different labels give different actual sites. Also each nominal unit edge in the resulting mesh is an actual star edge, of stretch at most $`C\Delta_y`$ at an endpoint $`y`$. With bounded lattice degree and injectivity, the *total* stretch $`S`$ of the fine mesh satisfies $`S\le C A`$.

## 3. Uniform fitting with a single rotation

Here is a discrete fitting bound that avoids integrating a worst-case angular error along $`L`$ consecutive steps. It applies to any square-coordinate triangular box whose fine triangles preserve orientation and have side lengths sufficiently near one.

For each fine triangle the affine edge map $`F`$ satisfies
```math
 |F^TF-\mathrm{Id}|\le C\sum_{\text{edges of triangle}}(\ell-1).
```
Indeed the three squared lengths on $`a,b,b-a`$ determine the three independent entries of the Gram matrix, and here all $`\ell\ge1`$. Orientation is preserved in our box since every labeled step is its nominal vector plus $`O(A)`$. By polar decomposition $`F`$ is within the same error bound of a proper rotation. When two such triangles share an edge, their rotations differ in operator norm by at most the sum of their two errors: both send the common nominal unit direction to within their errors of the same actual vector, and the difference of two planar rotations has the same norm on every unit vector.

Each square-coordinate cell consists of two triangles. Choose the rotation $`R_{ij}`$ of one triangle as the cell rotation. On every cell edge the actual vector differs from $`R_{ij}`$ applied to its nominal vector by at most $`C`$ times the cell's total stretch, including the diagonal. Adjacent cells share one unit nominal edge and hence their rotation difference is bounded by $`C`$ times their two cell stretches. Let $`V`$ be the sum of the differences across the nearest-neighbor cell adjacencies; then $`V\le CS`$.

For a $`k\times k`$ cell box, there is a cell rotation $`R_*`$ with $`\sum_{ij}|R_{ij}-R_*|\le CkV`$. To see this, sum over ordered pairs of cells, comparing them along a horizontal-then-vertical path. Each adjacency is used by at most $`k^3`$ pair paths, and averaging over the $`k^2`$ choices for the second cell gives the bound. Some row has total deviation at most $`CV`$, and comparing any row to that row by the corresponding vertical paths adds at most $`V`$. The same argument for columns gives total deviation at most $`CV`$ along *every* row and column. Along any horizontal or vertical grid line of vertices, use the adjacent row or column of cells (on the inside at the outer boundary). The accumulated step error relative to $`R_*`$ along any segment of that line is at most $`CS+CV`$, by the cell edge estimate and the row or column bound.

Use two such segments from $`p_{00}=x`$ to $`p_{ij}`$ to obtain
```math
 |p_{ij}-x-R_*(ia+jb)|\le C S\le C A\le C' L^2/D.
```
This does not use a continuum rigidity theorem.

## 4. Coverage and remaining gap

The rotated nominal box contains all labels within radius $`L`$ of $`x`$, since each basis coefficient has magnitude at most $`2L`$ for these labels. For a site of $`B(x,L-1)`$, a nearest lattice label is within the covering radius $`1/\sqrt3`$, so belongs to this disk and its actual image lies at distance at most $`1/\sqrt3+C' L^2/D<1`$. It must be the site itself by unit separation. This completes the larger-scale correspondence.

At $`L=o(\sqrt D)`$ the error goes to zero and the sum of all length excesses of the full local mesh goes to zero too. This still allows many positive but arbitrarily small excesses. No lower bound on a nonzero stretch is known here, and the rotations at different centers need not represent a single global crystal. Those are the remaining obstructions to the exact multiplicity argument.
