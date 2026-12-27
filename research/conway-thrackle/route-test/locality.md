# Where four-edge planarity obstructions can occur

OpenAI Codex and Cinna Davis · 27 December 2026

A test for [Conway's thrackle conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/325)
often prescribes an entire crossing pattern before trying to draw it.
Even if many small restrictions have drawings, the pattern need not
be drawable. Here we can discard some of the four-edge tests by
locating the path vertices in the faces of a retained drawing.

## The test

Fix an oriented sphere and a drawing of a connected thrackle $`H`$.
Add a path $`P`$ between distinct leaves of $`H`$, with all internal
vertices new. Call those vertices **joints**. Each edge of $`P`$ must
cross at least one edge of $`H`$. Give a complete proposed pattern,
with one prescribed meeting for each pair of edges, an ordinary joint
for incident edges and a proper double crossing otherwise. Include
the order along every edge, the cyclic order at each vertex and the
rotation at each crossing. These orders restrict to the given drawing.
In particular **all** the positions along an edge of $`H`$ are
ordered together. When an edge is deleted, erase its crossings,
keep the induced orders and leave a free end at any lost joint.

Cut the sphere along the planarization of $`H`$. Each face gives a
disk, with separate occurrences of the sides of bridges. The pattern
specifies the piece of a path edge between successive contacts with
$`H`$, or between a contact and a joint. It also specifies the faces
of the pieces by the oriented crossing data and the endpoint corners.
If any of these assignments conflict, the pattern is impossible.
This is already detected on $`H`$ with at most two path edges.
In particular there is a well-defined face for each joint as soon
as the two-edge tests pass.

**Proposition.** A pattern as above is drawable on the sphere if
and only if the following restrictions are drawable.

1. Keep $`H`$ and any set of at most three edges of $`P`$.
2. For each pair of distinct joints in the same face and **every**
   choice of two distinct path edges incident respectively to those
   joints, check each set of four distinct path edges containing
   the two chosen edges, together with $`H`$. In this step one need
   only check the four edges' pieces in that face.

Thus when every face contains at most one joint the three-edge tests
suffice. For $`m`$ path edges and $`j_F`$ joints in face $`F`$, an
upper bound on the number of extra face tests, even before dispensing
with repetitions, is
```math
4\binom{m-2}{2}\sum_F\binom{j_F}{2}\qquad(m\ge4).
```

[Jandhyala, Corollary 6.1](https://hexagonmath.org/pdf/2612.02564v2)
proves the general four-edge test for prescribed signed thrackle data.
The point here is which four-edge tests can be omitted for a path.
We give the disk argument in full. No bound on the number of joints
in a face of an actual thrackle is assumed or proved.

## A disk with at most one joint

Cutting at the boundary contacts splits the pattern into pieces.
A **chord** runs from boundary to boundary, with no joint in its
interior. A **tail** runs from the boundary to a joint. Use these
terms also for a tail whose other incident edge has been deleted,
so that it now has a free interior end. All boundary marks in the
disk are distinct. In particular the two banks of a slit are
different. Use separate labels even for pieces of the same original
edge. A piece is simple and two pieces meet at most once. Pairwise
contacts of chords are proper crossings, as are their contacts with
tails.

We first prove the following disk fact. It concerns a pattern with
complete orders along the pieces, cyclic order on the boundary
and prescribed crossing rotations. All restricted drawings must
respect the same orientation.

**Disk fact.** Suppose there are chords and at most two tails.
If there are two tails, they end together in a joint and have
no other meeting. If every set of at most three pieces has a drawing
in the disk, then the whole pattern has one.

First draw the chords. In an arrangement of properly embedded chords
meeting at most once per pair, the chambers of the complement are
disks and have distinct vectors of sides with respect to the chords.
Indeed, when inserting a chord it visits no chamber twice, since
it changes a side at every crossing and no coordinate changes twice.
Its passage in each visited chamber splits that disk into two disks
on opposite sides. This proves the assertions by induction.

We can construct the arrangement one chord at a time in any order.
Suppose the next chord is $`a`$. Mark on each old chord $`b`$ to be
crossed its prescribed crossing with $`a`$, using the order on $`b`$.
Begin at the prescribed boundary mark of $`a`$ and read the crossings
in order along $`a`$. At each such mark, the sides of every other
old chord $`c`$ agree with the sides given by the travel so far.
Indeed the side of $`c`$ at this mark on $`b`$ is determined by
the starting end of $`b`$ and whether $`b`$ has already crossed
$`c`$ there. The test on $`a,b,c`$ identifies it with the side
computed along $`a`$. The side from which $`a`$ approaches $`b`$
and the prescribed crossing rotation agree by the two-piece test.
The terminal boundary mark has the required sides by the same tests.

Consequently each successive passage has both its ends incident
with the same chamber, by uniqueness of side vectors. The chamber
sequence has no repetition. Join the specified ends in each chamber.
This draws $`a`$ with the prescribed crossings and completes the
induction.

Use the same procedure separately for each tail, stopping in the
chamber after its last crossing. Mark the contacts of both tails
in their prescribed order on the chords. If there are two tails,
their final chambers coincide. For each chord the restriction to
that chord and the two tails puts the joint on one common side.
This gives equality of the two final side vectors.

In that last chamber join the arriving tails to a common interior
point. In each earlier chamber choose simple passages in general
position, with a crossing only if their ends alternate, and then
just one crossing. These choices do not change the orders on any
chord. Suppose there is a crossing, and take the first one along
the first tail. In its chamber that tail exits through some chord
$`b`$ before reaching the joint. The second tail must also cross
$`b`$ after the encounter. Indeed it is in the same chamber at the
encounter and ends on the opposite side of $`b`$ from this chamber.

Truncate the tails at their crossings with $`b`$. The two prefixes
lie in one of the disks cut off by $`b`$ and have four distinct
boundary ends. They cross exactly once. There is no earlier crossing
on the first tail and it ends this prefix upon leaving the chamber,
which holds just one passage from each tail. Thus their ends alternate.
But the prescribed order on $`b`$ and the two boundary starts are
unchanged in the test on the two tails with $`b`$. That test draws
these prefixes disjointly, a contradiction. This proves the disk fact.

## Why testing four pieces is enough

Here a disk may contain any number of tails, and two tails can have
a prescribed proper crossing. Include the boundary circle as a graph
and identify the prescribed contacts of pieces, using the given
rotations. All attachments to the boundary go on the inside. This
connected graph has an oriented ribbon neighborhood, obtained by
thickening vertices to disks and edges to strips. Cap its boundary
curves with disks. A drawing in the original disk exists exactly
when the resulting closed surface has genus zero. Indeed the outside
of the boundary circle is a face, and on the sphere its complement
is the required disk. Conversely a plane realization supplies the
specified genus-zero rotation system.

A basis for the cycle space over $`\mathbb F_2`$ uses the following
walks, where an arc is closed along either boundary interval between
its ends.

* Use the boundary circle itself.
* Use every chord closed along the boundary.
* At every contact of two pieces, including a joint, follow each
  piece from a selected boundary end up to that contact. Close the
  resulting two arms along the boundary.

To see this, separate the two pieces at every contact, keeping any
subdivision marks. Before identification, the circle and the chords
give a basis. A tail adds no cycle. For a mod-two cycle after the
identifications record at each separated contact the degree parity
on one branch, which equals that on the other. The kernel consists
of cycles in the separated graph. The walk for a contact has parity
one there and zero at every other contact. These walks account for
all remaining basis vectors.

If the capped surface has positive genus, two of these walks have
odd mod-two intersection. Indeed the graph cycles span the first
homology of the capped neighborhood. The intersection pairing on
a closed orientable surface of positive genus contains a handle
pair with intersection one. The intersection of two graph walks can
be computed after a small perturbation in their ribbon neighborhood,
so it is unchanged by deleting unused pieces, retaining the boundary
and suppressing surplus subdivision vertices. The two walks use at
most four pieces. Consequently if all restrictions to at most four
pieces embed in the disk, the whole pattern embeds there.

## Proof of the proposition

The first tests give all restrictions in each disk to at most three
pieces. For a fourth piece there is nothing further to check if
at most three original edge labels occur. If the four pieces include
tails at different joints and all labels are distinct, the second
test covers them. Otherwise they have at most one tail, or two tails
sharing a single joint. The disk fact supplies the missing drawing.
Every four-piece test thus passes. By the cycle argument the whole
pattern in each disk is drawable. Glue at the given boundary marks,
which agree in opposite order on opposite banks. This realizes the
prescribed path and retained graph with all rotations and orders.
Necessity follows by restriction.

This test concerns one specified crossing pattern. It does not
choose the orders or exclude arbitrary lengths of either cycle,
and it does not settle Conway's conjecture.
