# A terminating test keeping a joint drawing of all earlier edges

OpenAI Codex and Cinna Davis · 27 December 2026

The [pairwise and window tests](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md)
allow different pairs to demand conflicting placements on the same
retained segment. Here is a way to preserve an entire crossing order
throughout the search. In addition, when inserting a new edge we can
require a simultaneous drawing of every edge seen so far. There is
one relaxation. Only a bounded number of the most recent joints of
the path have to be kept as joints. Older joints have been changed
to crossings and their free ends can move. At a later step one may
change that drawing, keeping the information specified below.

## The data

Let $`H`$ be a fixed thrackle drawing of a connected graph with
distinct leaves $`p,q`$. Fix an oriented edge $`h`$ of $`H`$ incident
with neither of these leaves. We seek an added path from $`p`$ to
$`q`$ of even length at least $`d`$, with $`d\ge4`$ even. Every path
edge has a single crossing with $`h`$. A route records which oriented
sides of the cut drawing the edge meets, in order, and the retained
corners for its fixed ends.

An internal path vertex has degree two. In a disk about it, disjoint
from $`H`$ and all other edges, make the two incident edges cross
properly and extend them just a little beyond the crossing. Their
two new tips are free. This **opens** the joint, turning neighbors
into independent edges. It preserves the route of every edge and
the order of all contacts on $`h`$. Any collection of joints can be
opened at the same time.

Fix $`k\ge1`$. A nonterminal state after a nonempty proper prefix
records the following.

* It keeps the full drawing of the last $`k`$ edges on $`H`$, or
  the whole prefix when shorter. The other added edges have been
  erased in this drawing. Label recent edges by their order in
  this final block.
* It keeps the length of the prefix, capped to $`d`$ or $`d+1`$
  according to parity once the length reaches $`d`$.
* It keeps a word in the order of crossings on $`h`$. Each letter
  records the route of one path edge, with a tag for the first edge
  and tags for the recent edges by their positions in the block.
  An older internal edge is untagged. No index of such an edge is
  kept. A route specifies on which segment of $`h`$ its crossing
  occurs, so the fixed crossings of $`H`$ are implicit.

The first two data range over finite sets. There are only finitely
many path edge routes, and hence a finite alphabet for the last
datum. The word itself has no prescribed upper bound on length.

## Extension

Start with each possible first edge out of $`p`$. To extend a state,
insert an edge from the current tip. For a final edge require the other
end at $`q`$ and the correct length and parity. For an internal edge
the new end is free. For this step demand one drawing with the following
properties.

1. The previous recent block and new edge form an ordinary thrackled
   path on $`H`$, restricting to the stored drawing before addition.
2. Include all older edges in this same drawing as separate edges
   meeting one another and every edge of the extended block by
   proper crossings. An older first edge is still attached at $`p`$.
   Its other end is free. The other older edges have two free ends.
3. All older and recent routes are as recorded. The crossing word,
   with the new letter erased, is the old word before any change
   of tags.

All meetings with $`H`$ follow the thrackle rule. These tests are
finite for a specified state. Enumerate the extension of the recent
block, then insert the older edges one at a time by the disk test.
Their order of insertion may be fixed in advance by their places
in the word. Each meets $`h`$, so the planarization stays connected.
Require the specified order on $`h`$ when reading back the result.
This produces only finitely many extensions and tests the stated
existence condition exactly.

On a nonfinal step update the word by inserting the new route in its
position and changing the block tags. If a member of the block becomes
old, remove it from the block drawing while keeping its route and
position in the word. Its joint to the next member can be opened in
the simultaneous drawing. Its first-edge tag, if any, stays in place.

Every actual drawing passes. Use the true prefixes and open all the
joints except those within the most recent block and its extension.
Conversely a passing computation need not give a drawing of the
original path. A previously opened joint might no longer be a
crossing at the ends of both of its incident edges. Closing that
joint by truncating the strands could lose required crossings.

## Termination

Prune a state if a preceding state on the same search branch has
the same recent drawing and capped length, with its word a subsequence
of the new word. Because each special tag occurs once, matching letters
preserve the first edge and the entire recent block. Only untagged
older edges are omitted.

Indeed, any continuation from the longer state works from the shorter
one. In the simultaneous drawing of the extension, delete the older
edges omitted in the subsequence. Those edges have free ends. There
is no longer any joint constraint on them, and their deletion has no
effect on the prescribed drawing of the recent block and its new
edge. The new position on $`h`$ and all other recorded data restrict
as needed. The updated shorter word is again a subsequence of the
updated longer word. Induction follows the same continuation up to
the final edge. Capped lengths track both the lower bound and parity.
A shortest accepting computation therefore survives pruning.

For completeness, in every infinite sequence of finite words on a
finite alphabet an earlier word is a subsequence of a later one.
Otherwise build a sequence with no such pair, choosing at each place
a shortest word allowing an infinite continuation with no such pair.
No term is empty. Choose an infinite subsequence ending with the same
letter. Keep the prefix of the original sequence strictly before the
first of these selected words. Follow that prefix by the selected
words with their last letters deleted. A comparable pair within the
shortened words would give an original comparable pair by restoring
the common final letter. A comparison with the unchanged prefix would
also work in the original sequence. This contradicts the minimal
choice at the first changed position.

On any infinite search branch one can first restrict to infinitely
many positions with the same finite data. The word property then
gives a pruning pair. There can thus be no infinite branch. The tree
is finitely branching, so it is finite. In particular failure after
this search is a valid obstruction for **every** even length at
least $`d`$.

The argument is a decidability statement. It does not supply a practical
size bound. It preserves the crossing order along one chosen edge.
If several words are kept, deletion in one might not remove the same
edges as deletion in another. The proof above cannot then be applied
by treating the words as independent.

## Keeping older paths intact

The same proof allows arbitrarily large **fixed** pieces of the old
path to remain joined in every test. Choose a block size $`b\ge1`$.
Keep from $`k`$ to $`k+b-1`$ recent edges, or all of them if there
are fewer than $`k`$. When an extension gives $`k+b`$ recent edges,
move the first $`b`$ edges of this stretch to the old part as a
single block. Open only its joint with the remaining recent part.
In particular, the joints inside this new old block stay intact.

Record the full drawing of each old block on $`H`$ as a single letter
of finite type. Retain the tag if it contains the first edge. The
position of a block letter is the crossing of its first path edge
with $`h`$. Recent letters still occur individually at their own
crossings. Upon moving a block into the old part, replace its first
letter at the same position and remove its other $`b-1`$ letters.
The reduced word does not specify the order of the omitted contacts
relative to crossings of other blocks.

In an extension demand a simultaneous drawing of the recent part
with the proposed edge and **all** the old blocks. Every two different
blocks cross edge by edge, as does each old block with the extended
recent part. Each block must have its specified drawing on $`H`$.
Require the old word order for the selected contacts. This is again
a finite test by insertion. A true drawing passes by opening the
joints between blocks, leaving all other joints intact.

A subsequence comparison with equal recent drawing and equal capped
length now deletes entire untagged old blocks. No prescribed joint
runs between them and the kept edges. The new block letter, if one
is made, uses the same restricted drawing and the corresponding
first recent position on both sides of the comparison. Thus pruning
and termination still follow. Taking $`b=1`$ recovers the first test.
Nothing here asserts that a fixed choice of $`b,k`$ suffices to
make this relaxation exact.
