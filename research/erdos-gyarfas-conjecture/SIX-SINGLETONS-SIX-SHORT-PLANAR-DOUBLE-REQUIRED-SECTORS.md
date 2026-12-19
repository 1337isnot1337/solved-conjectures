# Every doubled pair forces two stable long-face incidences

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). A structural lemma for the simple planar marked-free six-genuine-short singleton conformal block. No independent review, priority claim or general conjecture resolution.

Keep both physical tags of any doubled pair A–C while choosing either in the simple planar frame. At each endpoint the retained tag uses its majority leaf, and its two **other** spokes attach to different leaves. In the face F through those two other spokes at A, there is therefore a switch at A, for either representative choice. The face cannot contain C: the facial boundaries in a simple 3-connected plane graph are induced, so if C were on F, the retained A–C edge would have to appear on F, contrary to its sector at A. If F were short (virtual length six), the switch at A would make it a compressed square with no other switch. The part of its physical expansion avoiding the inside of A is a length-four path from one leaf of A to the other, disjoint from the star at C. The two real double tags, together with the two-edge leaf-to-leaf path inside C, give another length-four path between the same leaves of A. This would be a simple physical eight-cycle. Hence F is long. The argument is symmetric at C.

## Stable consequence

Use the [stable excess identity](SIX-SINGLETONS-SIX-SHORT-PLANAR-STABLE-EXCESS.md). All synchronized tag choices can independently be turned away from any specified face, and the above sector is switched under every choice. Thus the particular opposite-edge switched face required at each of the 2d cubic true roots has **positive stable excess**, not just positive excess in one representation. The required degree-four counts are still one stable switched face at each noninterleaver and two at each interleaver. Therefore the total mandatory stable-incidence count is
`2d+(6−2d)+I=6+I`.
A stable face with q>=1 can supply at most 1+2q<=3q of these incidences by choosing its minimum-excess representation and using compressed length at least four. Since the stable budget is d+I−s for s synchronized pairs, necessarily
`6+I <= 3(d+I−s)`.
This strictly strengthens the bound in the earlier note. In particular one deletion with I<=1 is excluded immediately; at one deletion with I=2 or two deletions with I<=1 all doubled pairs must be split; at three deletions there is at most one synchronized pair.

For layout audits there is also a stronger condition than switched-root coverage alone: every cubic true root must switch in at least one listed positive-switch long face which does **not** contain its mate. An omitted zero-switch long face does not affect this test.

At three deletions, if there are three virtual decagons with two switches each (222), every switched incidence is compulsory at its cubic endpoint. No long face in that profile can use any doubled edge: a split edge would switch at one end in its incident face, in the wrong sector, and a synchronized edge would have a two-switch long side which also violates the compulsory count. Thus no face contains both ends of a doubled pair, every doubled pair is split, and both of its edge-faces are short. This is a restriction on that profile, not by itself an exclusion.
