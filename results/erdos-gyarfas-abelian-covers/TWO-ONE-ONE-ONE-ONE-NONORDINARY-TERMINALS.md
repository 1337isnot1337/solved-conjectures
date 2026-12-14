# All ordinary-ended nonordinary-stem continuations fail after clean shortening

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Structural partial, directly self-audited. No independent review, priority claim or conjecture resolution.

Consider a terminal five-port module from [the ordinary-ended continuation table](TWO-ONE-ONE-ONE-ONE-NONORDINARY-CONTINUATIONS.md), with two remaining disjoint genuine short roots. Assume there are no further ordinary doubles and neither genuine short root loses two incidences. Under absence of physical 4-, 8- and 16-cycles this is impossible. A further continuation which reaches another short-star leaf and a genuine short root losing two incidences are not covered.

## Labels and the scope of the terminal argument

The signed local types of the four terminal modules are:

| Module | Relative sign groups | Sizes |
| --- | --- | --- |
| AW | B,T,X,X against W | 4+1 |
| BT | A,W,W,X,X all equal | 5+0 |
| AW followed by TX | W,Y,Y against B,X | 3+2 |
| BT followed by WX | A,W,X against Y,Y | 3+2 |

Here the initial B,T group has sign zero and A,W,W sign one. When a literal pair with equal labels is absorbed through its ordinary third neighbor, that neighbor's new label is opposite the common sign: the shortest return to it from the paired site is the added two-path. The physical return replay in the cited note independently gives the same signs from lengths of matching-compatible returns. Each displayed module has tight all-one-color ports, and the retain/delete/bicontraction operation preserves the signing.

In any doubled pair to a genuine short root, the two effective signed tags must agree, since their two-edge circuit is conformal in the parallel-class reduction (either copy can be used in the same matching term). Thus a pair with unlike module labels has different short leaves, and a pair with like labels has the same short leaf. In the former case the retained spoke at the short root is in its double group, in the latter it is its singleton. The two short roots have the same color and cannot double each other. The hypotheses therefore leave d=0,1 or 2 double deletions, one at most per short root.

The clean-factor argument for a non-Heawood trisum uses total excess 4-2d, and at most one additional interior for each of the d adjacent pairs; it gives a cubic factor with no special vertex inside, supplying an unchanged square. A square brace of order four would include an ordinary vertex keeping degree three, impossible. The [clean minimal-leaf argument](https://github.com/1337isnot1337/solved-conjectures/blob/6fafc8cffba4c58f61183da7628eb85e0f1ea8d2/research/erdos-gyarfas-conjecture/TWO-ONE-ONE-ONE-ONE-FIVE-PORT-TERMINAL.md) uses only the short roots and literal ordinary edges in the leaf that avoids the exceptional module; it applies unchanged.

## Planar and Heawood

The [initial 3+2 proof](https://github.com/1337isnot1337/solved-conjectures/blob/6fafc8cffba4c58f61183da7628eb85e0f1ea8d2/research/erdos-gyarfas-conjecture/TWO-ONE-ONE-ONE-ONE-FIVE-PORT-TERMINAL.md) extends to every 3+2 row without using the names of the sites. At d=0 it uses only the 3+2 rotation, the two interleavers and the virtual economy, treating every short face through the module as potentially unusable. At d=1 a mixed pair can delete the minority tag, leaving 3+1 and the neighbor/fan argument; a same-minority pair leaves a module singleton on the seam where the short root also has a singleton; a same-majority pair leaves 2+2 and the short singleton forces the same contradiction. At d=2 two mixed pairs can delete both minority tags and make the module constant. Otherwise a same-majority pair is present (there cannot be two same-minority pairs, or a same-minority pair and a mixed pair). Retain majority on the mixed seam if there is one. The remaining cubic module has a double-group majority spoke on the same-majority seam, so one face switches at it and at its paired short singleton. The Euler equality forbids this. In Heawood after deleting two tags, a constant module leaves two distinct short negatives (same-color roots). If both pairs are same-label, the singleton on the retained minority seam cancels at the module and only one negative remains. In the remaining case a same-majority seam contributes one negative to the module and its own singleton contributes another; the off-seam negative of the mixed mate misses the module, so those three edges cannot be a star. The cut criterion excludes all three patterns.

For a constant five-port module the real switches alone never meet the planar Euler requirement: at most 8-2d versus 10-2d. Heawood with two deletions would have the two distinct singleton negatives, not a cut.

For the 4+1 row at d=0 the two real roots must interleave and all virtual faces are short. Both must neighbor the module via a spoke silent on both sides. The only such spokes are the two consecutive middle spokes of the majority group; their common face would switch twice. At d=1, a mixed pair may delete the unique minority, giving a constant module and insufficient Euler corners. For a same-majority pair the 3+1 module requires the other real root to interleave and all virtual faces short; its silent common spoke gives the physical eight-rim around the module by the same argument as in the initial proof. At d=2 a mixed pair can delete the minority to make the module constant. Two same-majority pairs are actually impossible in this row: among B,T,X,X just TX can support a same-leaf pair. BT and BX have length-six returns, ruling out a same leaf by an 8-cycle, and XX is the repeated site. This also excludes the last Heawood option.

Thus any disjoint initial five-port continuation which ends in these frames either creates a physical power-of-two cycle of length at most sixteen or loses at least two incidences at a genuine short root. No assertion is made about the latter thick seam or a stem which merges another short star.
