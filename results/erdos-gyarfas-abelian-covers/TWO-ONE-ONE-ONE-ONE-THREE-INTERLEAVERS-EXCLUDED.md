# The marked simple planar brace cannot have three interleavers

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Directly self-audited structural partial, with no independent review or priority claim. The statement concerns the planar subcase of a six-defect block, not the conjecture.

Under the assumptions of [the marked planar incidence lemma](TWO-ONE-ONE-ONE-ONE-PLANAR-INCIDENCES.md), the simple planar brace must have **four** interleaving roots. In particular, the case of three interleavers is impossible already assuming there is no physical 4- or 8-cycle; no assumption about a 16-cycle is needed.

Suppose there are three interleavers. By the incidence lemma the three long faces each lift to length ten. By [the triple-incidence argument](TWO-ONE-ONE-ONE-ONE-NO-TRIPLE-INTERLEAVER.md), each interleaver belongs to exactly two long faces, and those two sectors are adjacent. At such a root, the two faces share one spoke. Call the remaining spoke not bordering either long face the *outside edge* of the root. Its other endpoint belongs to the third long face but neither of its first two: all neighbors are on long faces, and the first two faces are induced. The open edge is wholly outside the union of the three closed faces. The open edges for distinct interleavers are disjoint, and their endpoints on third faces avoid all pairwise face intersections. We will find two of those edges whose endpoints alternate around the boundary of the same complementary disk, contradicting the Jordan curve theorem.

Let F, G, H be the three long faces. Each pair of faces meets in at most one edge, one vertex, or not at all by proper intersections. There are two distributions of the three roots among the face pairs:

### One root per pair

Each pair shares an edge at its root. If the three faces also contain a common vertex P, it is not a root and all three shared edges have P as the other endpoint. The union is a disk, formed by gluing three closed disks along the three spokes of that common corner. Its outer boundary visits the three roots in order, with one open arc from each face between successive roots. The outside edge at each root ends on the arc opposite it (the arc of its third face). In boundary order two roots and their two ends alternate; hence they would have to cross in the complementary disk.

If there is no common vertex, use the following observation, also used below.

### The three-seam configuration with no common vertex

If all pairs meet but the triple intersection is empty, the complement of the union has two disk regions, and each boundary goes cyclically through one arc from each face. More explicitly, glue F and G along their common edge to form a disk. H lies in its complementary disk and meets its boundary in two disjoint contacts (one on F and one on G). Each contact is an edge or a point. The two boundary arcs of H between those contacts divide the outside into two disks; the complementary part of each disk boundary uses an arc of F and an arc of G connected at one end of the F–G edge. This follows by applying the Jordan curve theorem to an arc in the interior of H joining the two contacts and then following the corresponding outer arc of H; the other side is identical. A point contact can equivalently be widened inside a tiny disk disjoint from the three outside edges and their endpoints. In particular, the two ends of any shared edge appear in different complementary boundaries. Each interleaver is an endpoint of a shared edge and its outside edge enters the corresponding complementary disk. The outside endpoint lies strictly on the boundary arc from the third face. Two roots on the same disk boundary necessarily represent different face pairs; the boundary alternates between seams and arcs of the individual faces, so the two pairs of endpoints alternate. Since there are three roots and two disks, this is impossible.

### Two roots on one pair, one on another

Let B and C share F and G and let A share F and H. The full intersection of F and G is the edge BC; that of F and H is the common edge at A. There is no triple intersection since neither B nor C belongs to H. If G and H meet, apply the three-seam observation. Otherwise the three faces form a disk by gluing in the order G, F, H. Its boundary, in one orientation and with B and C named accordingly, passes A, then B, then the open G arc, then C, then the open H arc, and returns to A. The outside edge at A ends strictly on the G arc and the outside edge at B ends strictly on the H arc. Their endpoints again alternate in the complementary disk.

Both distributions are impossible. This does not address the four-interleaver layout, nor any nonplanar, parallel-simplified, overlapping, or non-brace layout.
