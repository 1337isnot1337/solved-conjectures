# Kelly–Ulam: rare fingerprints in a reconstructed interface

**2026-12-14 | Status:** Partial reconstruction theorem, with a family beyond the preceding group-order bound. Self-audited, not independently reviewed; exact priority unverified. The general conjecture remains open.

## Conditional size bound

Work with the aligned, one-row-deleted records extracted in [EXTENDIBLE-SKELETON-INTERFACES.md](EXTENDIBLE-SKELETON-INTERFACES.md). The full binary array is x on B x R, with m=|B|; A is the known effective skeleton group acting on those coordinates. A fingerprint E is any Boolean predicate supported on a fixed proper subset U of rows. For example, it can prescribe all the entries of specified rows. Use kappa for the number of a in A, with multiplicity of group elements, such that E(ax)=1.

**The graph is reconstructible if some fingerprint satisfies**

    0 < kappa,    |U| + floor(log2(2 kappa)) < m.

This is a deck-visible criterion. It replaces the previous global |A| bound by a count of images agreeing with a particular partial observation. In particular kappa=1 suffices if |U|<=m-2. The criterion is a sufficient one, not a claim that rare fingerprints must exist.

### Proof

For any Boolean E on U, expand it as a disjoint sum of complete assignments on its finitely many dependent binary coordinates. Each assignment is a product of literals on U. Hence the proper-row averaging identity of the preceding note computes kappa exactly from the deck. The same observation applies to E times any product F of literals as long as the union of their row supports has fewer than m elements.

For a candidate array x let nu_x be its unnormalized image-count measure: place one unit at ax for every group element a. Restrict nu_x to E=1. Every same-deck candidate has the same positive restricted mass kappa. If two candidates x,x' are in different orbits, their restricted supports are disjoint, and the support of the signed difference of the restricted measures has at most 2 kappa points.

On that support choose a literal on a coordinate which varies, and retain its smaller nonempty fiber. Iterate until a single point remains. The test F given by the product of selected literals then has degree at most floor(log2(2 kappa)). It uses at most that many additional rows, possibly fewer. It follows that E F is a recoverable test. But the integral of E F against nu_x-nu_x' is the nonzero signed mass of the isolated point. This contradicts the equal decks. Thus every legitimate reconstruction has the same orbit of the cross array on the recovered skeleton.

For kappa=1 there is also a direct method: the deck values of the averages of E x_(b,u) read every entry of the unique array image passing E. These averages spend one more row at most; the remaining two-row slack ensures the proper-row condition. No reliance on identifying an image in a particular card is needed.

## Application with factorial skeleton symmetry

Let s>=2, m=s+4, and take H to be a monochromatic cycle on m vertices and R an independent set of 2^s vertices of a different color. Take B=H. The cycle is deletion-extendible because every isomorphism of the surviving paths preserves endpoints, exactly the pair of neighbors of the deleted vertex. The erased skeleton has the product symmetry D_(2m) x Sym(2^s), with effective order 2m (2^s)! on the array, far above the old threshold 2^(m-1).

Choose two consecutive cycle vertices and give their rows all zeros and all ones, respectively. Choose s other cycle vertices and enumerate the R columns by all binary strings of length s; give those s rows the successive coordinate bits of that enumeration. Leave the remaining two cycle rows arbitrary subject to being nonconstant. Let E specify the first two rows and the s coordinate rows. Every image meeting E must send the only all-zero and all-one rows to the prescribed ordered adjacent pair, so its cycle permutation is the identity. The chosen s rows then distinguish all columns, so the column permutation is the identity as well. Thus kappa=1 and U has m-2 rows. The colored deck reconstructs all these arrays despite the factorial group size. The example allows the final two rows to repeat each other or a code row. No claim about arbitrary attachments in this highly symmetric family is made.

As before, through a unique asymmetric ordinary anchor one may regard these two colors as named shadows of the residue, so a colored-deck certificate yields an ordinary-deck certificate.

## A source of liftable sides

In a monochromatic d-regular H, the H-neighbors of a deleted vertex are exactly the vertices of residual degree d-1, so *every* deletion isomorphism lifts; the same holds for d=0, when the neighbor set is empty. More generally, suppose that within each fixed H color the distinct parent H-degrees are never consecutive. From the residual H-degree d' a survivor of that color has exactly one feasible parent degree in {d',d'+1}; a real card guarantees at least one, and the gap guarantees at most one. This makes the adjacency bit to the deleted vertex recognizable on the H card. Any color-preserving isomorphism between H-b and H-b' then preserves these bits and lifts by adding b->b'. This observation concerns degrees in H, not G; it lets either the previous global group-size bound or the new fingerprint bound be applied without explicitly enumerating deletion isomorphisms.

## Audit and prior art

- kappa counts group elements, not distinct images. This intentionally overbounds the number of points in each restricted support by its integer mass; stabilizers cause no issue. The isolating product is applied after restricting by E, so it does not spend rows to distinguish images that failed E.
- A common positive fingerprint count is known from the same deck. Therefore neither restricted support can be empty and they are disjoint for inequivalent candidates. The strict inequality is necessary for this proper-row argument; equality is not claimed to suffice.
- A dihedral automorphism of a cycle fixing two consecutive vertices pointwise fixes the entire cycle. After fixing those rows in the example, the complete set of distinct s-bit column patterns kills every relabeling of the independent side. Its two nonconstant filler rows cannot imitate the all-zero or all-one marker.
- [Alon, Caro, Krasikov and Roditty](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf) and [Radcliffe and Scott](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) are primary prior art for reconstruction by small features in group actions. [Farhadian](https://arxiv.org/pdf/1704.01454) uses unique induced anchors to align cards. The Boolean conditioning and isolation are general tools; here they are used with the previously recovered proper-row orbit tests. No priority is claimed for the general tools or for the exact conditional graph criterion without further review.
