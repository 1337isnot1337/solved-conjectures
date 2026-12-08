# Checkpoint 17: fixed-degree fractional packing has an integrality gap

Preliminary #743; refutes a rounding strategy for a prescribed labeling
of the degree rows, not the Tree Packing Conjecture with free labels.

At K7, fix the shapes and the labeled degree profile by taking
the shape of the first listed tree in each row below, and recording
its per-vertex degrees. The second option in a row has exactly the
same shape and labeled degree profile as the first.

    order  first option       second option
      7    03 15 26 34 46 56   04 13 26 35 46 56
      6    01 12 24 25 35      02 12 13 25 45
      5    01 06 14 45         04 06 14 15
      4    02 23 34            03 23 24
      3    16 36
      2    05

Choose weights 1/2 for each listed tree in the first four rows, and
1 for each singleton row. Every host edge now has total marginal
exactly one. In particular every real weighted-edge row bound (not
just the cut and edge-subset bounds of CP16) holds.

There is no integral packing with these shapes and labels. The
independent exact checker enumerates all permutations on the positive
support of each row, retaining only copies with the required degree
vector, and exhausts the Cartesian product. The initial six sets
have 36, 6, 6, 2, 1, 1 realizations. It also independently reduces
these lists by repeatedly applying two safe rules: an edge with one
possible owner must appear in that row, and a row owning an edge in
every remaining option removes that edge from all other options.
The resulting lists are exactly the table above. In the table the
largest row contributes either zero or two of {03,34}; the order-four
row contributes exactly one; all other rows contribute zero. Hence
covering both edges would force the largest row to be taken fractionally
with probability 1/2. Neither integral option works.

The witness lifts to every n>=7 by adding spanning stars at new
centers. Their fixed edges are disjoint from the old clique and the
degree rows isolate them exactly; feasibility projects onto the old
rows. This refutes rounding an arbitrary fractional fixed profile
even if the row family is chosen from the exact conjecture's orders.

The discovery search examined 702,452 balanced profiles up to global
relabeling in its seeded traversal at n=7 before the first gap; the
independent replay does not require NumPy or SciPy. The search is not
a full screen at n=7. Checkpoint 16's computation rules out this
fractional failure through n=6, since a fractional solution would
pass all its edge-subset tests.

## A minimum-size repair of the degree profile

The witness family itself does pack. Swap columns 1 and 6 in
each of the two largest degree rows. Before the swap those columns
have values (1,3) in the order-seven row and (2,0) in the order-six
row, so the two column sums are unchanged. The independent checker
verifies the following packing with exactly those revised degrees:

    7: 03 12 13 14 45 56
    6: 06 24 25 26 35
    5: 01 04 15 46
    4: 02 23 34
    3: 16 36
    2: 05

This changes four cells, the minimum possible: the difference of two
distinct balanced profiles with equal row totals has zero row and
column sums, so every affected row or column contains at least two
changed cells. This particular obstruction therefore cannot rule out
a construction that keeps degree assignments flexible.

## Structural interpretation and next step

When after forced-owner pruning each row has at most two options
and each edge has at most two candidate owner rows, exact packing
reduces to signed parity constraints. Use one Boolean variable for
which option each row takes. Required edges in a unique row force a
literal. A contested edge appears in one option of each of its two
owners, so exactly one of the two corresponding literals must be
true. A connected component has a Boolean solution iff the parity
of each cycle is consistent and any pinned values agree with the
implied parities along connecting paths. Unpinned inconsistent
components admit the all-half fractional solution. In the explicit
table edges 03 and 34 impose conflicting parity equations between
the order-seven and order-four rows. Lifting this observation to
design a favorable degree layout that rules out conflicting cycles,
or to repair them by reassigning degree slots, is still open here.

## Audit continuation

Searched the content of the 451 designated Principia Math Problem
source and site-backup solution files in the current public archive:
no exact title, source author pair, number aliases or the three
lead arXiv IDs. No Lean proof was run or verified. The Omega dev
problem subtree manifest has 2,785 files and no relevant path;
the public archive exceeded the download cap, so a complete content
scan remains pending. The Valency DataCite prefix plus exact phrase
returned no records. None of these is a proof that prior art is absent.
