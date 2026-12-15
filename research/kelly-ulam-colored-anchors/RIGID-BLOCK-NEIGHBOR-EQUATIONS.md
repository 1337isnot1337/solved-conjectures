# Kelly–Ulam: neighbor equations for mixed rigid-block erasures

**2026-12-15.** Restricted ordinary-deck certificate. Self-audited written proof only; no general solution, independent review, formal verification, or priority claim.

## 1. Recover full row-neighbor records

Use the setup of the [rigid-block erasure checkpoint](RIGID-BLOCK-ERASURE.md). The deck retains a partition A/B, A is rigid as a colored induced graph, and a chosen A-deletion card C identifies a single missing vertex a of A and has a unique alignment to G[A-a]. Now assume B has at least three vertices. A full row r of a vertex b in B includes its old color and its neighbors in the fixed representative of A. Let pi(r) be the visible key with its a-bit erased. Also retain an intrinsic signature s(b) as in the previous checkpoint, if desired.

Every B-deletion card still contains the whole of A. Its unique alignment to the fixed A lets us color every surviving B vertex by its **full row**. Restricting to B now gives the whole vertex deck of the full-row-colored graph on B. Its missing colors are known from card deficits. In that deck, the total number of edges of each unordered row pair is obtained by dividing the sum over cards by |B|-2. For an omitted vertex b whose row is r, its degree to any row t equals the parent total of edges of row pair {r,t} minus the corresponding card total. This also holds for t=r: count a within-row edge just once. The result is the deck-determined multiset of joint records

    rho = (r, s, d),    d(t) = number of neighbors in B having full row t.

The three fields are linked to the same deleted vertex, rather than to independent histograms. Equivalently d can be read by subtracting counts of the proper colored types on A plus two B vertices; the assumption |B|>=3 is used only for this step.

## 2. A linear system whose integral solutions exhaust the retained constraints

On the aligned card C, set H=C[B]. Each vertex u has the observable data pi(r_u), s(u), and the counts of its H-neighbors grouped by visible key. A record rho is eligible for u if these data agree with rho: for each visible key q, the visible neighbor count must equal the sum of d(t) over all t with pi(t)=q. This filtering never discards the true record.

Introduce a variable X(u,rho) for every eligible distinct record type. A type of multiplicity m is one variable per eligible vertex, not m indistinguishable variables. Write the following affine equations, with omitted variables interpreted as zero:

    sum_rho X(u,rho) = 1                  for each vertex u;
    sum_u X(u,rho) = m(rho)                for each record type rho;
    sum_{v adjacent to u in H} sum_{rho with row t} X(v,rho)
        = sum_rho d_rho(t) X(u,rho)        for each u and full row t.

The true parent gives a zero-one solution. Conversely every zero-one solution assigns every vertex a record, uses each type at its prescribed multiplicity, and matches that vertex's entire full-row neighborhood vector in H. Restoring A and the a-edges prescribed by the assigned bits yields a candidate meeting exactly these constraints. It need not have the full original ordinary deck. Thus zero-one feasibility is exact for this inventory test, not for general graph reconstruction.

Define L_u(X) as the sum of the variables at u whose full row has a-bit 1. If every L_u vanishes on the kernel of the coefficient matrix of the displayed equations, reconstruction follows: any two affine solutions differ by a kernel vector, so they have precisely the same restored edge set. Equivalently each L_u lies in the row space of that matrix. There is no need for the affine solution itself to be unique. The converse is not asserted: zero-one solutions can agree on the a-edges even when the real kernel contains directions moving an a-bit.

### Fixed-marker shortcut

Suppose some vertices have a unique eligible record, so their full-row vectors are fixed. A marker of this kind gives, for each visible key q, an equation for the sum of the unknown a-bits of its H-neighbors in q: use the component d(q with bit 1) and subtract all already forced contributions. Together with the known number of bit-1 records in each q, these equations reconstruct the a-edges whenever the resulting zero-one system is uniquely solvable. Full column rank is sufficient, but a zero or saturated sum also fixes all its bits. The marker equations refer to actual neighbors in the chosen card, not to an isomorphism that aligns different B-deletion cards.

## 3. Ordinary example with a genuinely mixed local bin

Take A to be the complement of the three-armed tree of lengths 1, 2 and k, k at least 5, and put a at the tip of the longest arm as before. Choose three distinct vertices x,y,z in A-a. In the given order on the path P6, use B vertices u0 through u5 with full neighbor rows

    {a}, {x}, {y}, {z}, {x}, empty.

Assign all B vertices the same initial color. This works with the **ordinary** deck: no B vertex participates in a triangle, since each has at most one A neighbor and adjacent B vertices never share a nonempty row. Every surviving A vertex is on an A-only triangle in each card, by the minimum remaining A-degree bound from the previous checkpoint. The deck's parent histogram of triangle counts and each omitted triangle count then guarantee that the positive-triangle color is recovered consistently even on every same-deck rival: deletion cannot create triangle incidence, and the observed positive count already equals the predicted total positive survivors. The A-deletion card at a is canonically identifiable and uniquely aligned, by rigidity of the complementary tree after the longest arm is shortened.

The two endpoints have identical intrinsic rooted types in the uncolored B path. Their visible rows are both empty, and each sees one neighbor of visible row {x}. All of these purely local data leave their bin mixed. The two interior markers at u1 and u4 share the visible row {x}. They have distinct **projected** neighbor vectors, however: the former sees {y}, the latter {z}, and each sees one empty row. Hence each matches a unique eligible record. The first marker's full-row vector reports a neighbor of row {a}; the second reports a neighbor of full empty row. Because each has only one neighbor with visible empty row, this forces u0 and u5 to take opposite, individually identified bits. All other bits are already fixed by their visible rows. Swapping the endpoints' bits would preserve the old intrinsic-signature inventory but violates these marker equations. This example shows the constraint added by the method; it is not a claim of a previously unknown reconstructible graph family.

## Audit and source context

- No survivor is named across differently aligned ordinary cards. Alignment uses the intact, rigid A within a B-deletion card, or the recognizable and rigid G[A-a] within the chosen A-deletion card.
- Projecting the neighbor vectors is valid even when one of the two full colors above a visible key is absent: the absent coordinate contributes zero. When the full color equals the center's color, the edge deficit still counts each lost edge once.
- Eligibility uses only the card and the known multiset, not the true unknown a-bits. In the marker example the distinguishing data of u1 and u4 are visible in C even before either endpoint's bit is chosen. X is indexed by distinct record types, so repeated records cannot create artificial choices of edges.
- [Weinstein, Reconstructing Colored Graphs, Lemma 5 (1975)](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) already refines the opposite block by its incidences into an intact rigid color class. The row-colored reduction is an instance of that idea. The step checked here is using its deck-derived neighbor vectors at the separate A-erasure card, with an exact constrained feasibility test and a linear sufficient certificate. No priority over consequences of Weinstein's method or other colored-reconstruction results is claimed.
- The recent [Aravind–Monikandan reduction](https://arxiv.org/abs/2601.00620) and [Dufresne et al., Section 3](https://arxiv.org/html/2604.16567v1#S3) do not resolve the unrestricted target. The previous checkpoint records contrary published and preprint claims and distinguishes them from an independently verified resolution. This note does not adjudicate those claims.

**Next obstruction.** If the homogeneous system moves an a-bit and there is an actual second zero-one solution, additional induced types or opposite-card compatibility must be used. A useful next step is to characterize such binary differences in regular or large mixed blocks, rather than treat every real null vector as a genuine ambiguity.
