# Restoring five-hole cuts on evenly subdivided ternary strands

Let $`G`$ be a simple cubic graph, let $`N`$ be a matching, and suppose that $`H=G-N`$ is connected and carries a nowhere-zero ternary flow. Orient its ordinary edges so that the ternary current is one. Suppress the degree-two sites of $`H`$ to obtain its native cubic bipartite core $`K`$. Each strand of $`K`$ runs from a ternary source to a ternary sink. Its internal vertices are the sites occupied by ends of the missing edges.

**Theorem.** Suppose every strand has an even number of sites, $`G`$ has girth at least six and cyclic edge connectivity at least six, and every relevant ordinary bond crosses at most five missing edges. Then all missing edges can be restored with magnitude two in a nowhere-zero five-flow in this ternary sector. The number of missing edges and the number of relevant bonds are unrestricted. Thus a failure under the five-hole arity bound requires an oddly subdivided strand. The four-hole theorem allows both parities at girth ten. [Four-hole restoration](BALANCING-MARKED-STRANDS-OF-THE-TERNARY-CORE.md)

For a shore $`S`$, write $`u,v`$ for the ordinary edges leaving and entering, $`m`$ for the number of crossing holes, and $`j(S)`$ for the signed outward sum of unit directions on them. A bond has two connected ordinary banks. The exact five-flow test is
```math
               j(S)\le C(S)=\frac{2u+7v}{3}.                       \tag{ES1}
```
A bond is relevant if $`m>C(S)`$. Since $`u-v`$ is divisible by three, the capacity is an integer. Passing both orientations of every bond gives the five-flow by one integral transshipment, with current $`-2j`$ on the holes. [Cut formula and physical reconstruction](RESTORING-TERNARY-TRIPLES-BY-DIRECTED-CUTS.md#one-integral-transshipment-for-the-odd-representatives)

Pair consecutive sites along each strand, beginning at either end. The pairs are the same from both ends and are actual ordinary edges. Call this matching $`P`$. The graph $`P\cup N`$ is a union of alternating circuits. If its $`P`$ edges all point the same way around a circuit in the ternary orientation, orient that circuit in this direction. Orient all other circuits arbitrarily, and read $`j`$ on $`N`$. At every shore, if $`k`$ edges of $`P`$ cross, conservation on the circuits gives $`|j(S)|\le k`$ and $`j(S)\equiv k\equiv m\pmod 2`$. If $`H`$ itself is a circuit, pair its even number of sites consecutively around the circuit. Every ordinary bond then has width two and capacity three, so this also restores the holes.

## An outward bond that fails must have a placement crossing more holes

An outward bond has $`v=0`$ and width $`w=u`$. Both banks contain branch vertices, since an all-site connected bank is a strand interval with one edge in and one out. Its boundary crosses each of $`w`$ different native strands once. Keeping the two native banks fixed, the cut can be placed at any ordinary edge of each boundary strand independently. Both banks stay connected. Write $`M`$ for the maximum number of holes crossing these placements.

If the chosen directions fail at the bond, then
```math
 M\ge \frac{2w}{3}+2, \qquad
 M\ge \lambda-\frac{w}{3}+1
          \quad\text{if both native banks contain a cycle},        \tag{ES2}
```
where $`\lambda`$ is any lower bound on the physical cyclic edge connectivity. These conclusions have **no upper bound on arity**.

For the first assertion, failure gives $`m\ge j(S)\ge 2w/3+1`$. It suffices to treat $`m=j(S)=2w/3+1`$. Suppose no move across a single endpoint of any crossing edge of $`P`$ raises $`m`$. Such a move changes just one site's bank, so its hole must currently cross. The $`2k`$ distinct sites on those $`P`$ edges consequently use at most the $`m`$ crossing holes. Thus $`k\le m`$, and the opposite inequality follows from $`j(S)=m`$. These sites now form whole circuits of $`P\cup N`$. Every one of their holes points out of $`S`$, so every paired edge must point in. These ordinary edges all pointed out in the ternary orientation. On each such circuit the paired edges are therefore coherent, contrary to the chosen orientation. A single slide increases $`m`$ and proves the first bound.

For the second assertion, choose one endpoint of each of the $`k`$ crossing paired edges so that all chosen endpoints belong to distinct holes. Hall's condition holds because any $`s`$ of the pairs provide $`2s`$ distinct sites, and a hole owns only two. On each boundary strand slide independently across its chosen site or leave it fixed. Each chosen hole can be made crossing or noncrossing, with all other holes' crossing statuses fixed. The range of $`m`$ among these placements is at least $`k`$. The cycles in both native banks lift in every placement, so the smallest $`m`$ is at least $`\lambda-w`$. Now $`k\ge j(S)\ge2w/3+1`$ gives (ES2).

## Applying the bounds through arity five

An ordinary two-edge bond has capacity three, and its paired boundary has size at most two. Among the other bonds with $`m\le5`$, only an outward three- or six-edge bond can fail. Indeed $`u-v\equiv0\pmod3`$, and an incoming arc makes every remaining capacity at least five. At width six the first bound of (ES2) gives $`M\ge6`$, and the resulting placement is itself relevant and contradicts the hypothesis.

At width three the second bound gives $`M\ge6`$ when both native banks contain cycles. Otherwise the tree bank of the native cubic bond is a singleton, by the cubic tree identity $`w=|S|+2`$. Failure requires all three strands at that branch to carry a crossing paired edge, and hence at least two sites each. Take the branch and its first two sites on each strand. This is an ordinary seven-vertex tree of diameter four. Its complement is connected by the placement observation above. The six sites cannot be mated within the tree, since such a hole would give a cycle of length at most five. Its six crossing holes therefore give a relevant ordinary three-edge bond in the outward orientation. This last contradiction proves the theorem.

## Localizing the five-hole test to the oddly subdivided strands

Now allow either strand parity, under the same connectivity, girth and arity hypotheses. On every odd strand choose any site in an odd-numbered position and call it a spare. Pair consecutive sites on either side. Together with the pairs on even strands these give an ordinary matching $`P`$ covering exactly the nonspares. The components of $`P\cup N`$ are alternating circuits and paths. The paths induce a matching $`Q`$ on the spares. Orient each path as a unit from one end of its virtual $`Q`$ edge to the other. Orient coherent closed circuits forward as before. The directions of the other closed circuits remain arbitrary.

For an oriented ordinary bond let $`q(S)`$ be the signed outward sum of these path-end demands and $`k(S)`$ the number of crossing $`P`$ edges. It suffices to choose the directions of $`Q`$ to satisfy
```math
             q(S)\le \max\{0,C(S)-k(S)\}
                  \qquad\text{on every relevant bond}.              \tag{ES3}
```
Indeed $`j(S)=q(S)-\partial P(S)`$, where the last term is the signed outward sum on the oriented pair edges. This proves the assertion when $`k(S)\le C(S)`$. A relevant outward three-edge bond cannot have $`k(S)=3`$, since the same Hall argument on its three actual paired edges, or the singleton-branch tree, would give an arity of at least six. A two-edge bond always has $`k(S)\le2`$. In the remaining case $`C(S)=4`$ and (ES3) asks for $`q(S)\le0`$. Failure would give $`j(S)=m=5`$ and $`k(S)\ge5`$. Sliding past either endpoint of every crossing pair must lower $`m`$ since an increase gives a six-hole relevant bond. The ten or more sites concerned must therefore be exactly the endpoints of those five holes. All these sites already have a $`P`$ edge, so they form entire **closed** circuits independently of every path orientation. The forward convention again excludes the failure.

There are only $`o/2`$ orientation bits in (ES3), where $`o`$ counts the oddly subdivided strands. The number of sites on any strand is unrestricted. The relevant bonds can be listed by deleting at most six ordinary edges and checking their two connected banks. Thus the sufficient test costs $`2^{o/2}`$ times a polynomial in the physical graph size. For example, spares joined by a path whose ends lie in the same bank of every relevant bond contribute zero everywhere. Arbitrarily many such paths can take either direction independently.

The [physical verifier](verify_even_ternary_strand_restoration.py) constructs a girth-ten graph in which an ordinary outward six-edge bond crosses five holes. The paired edges and holes form one ten-cycle there. Its two directions have different outcomes under integral transshipment. The direction prescribed by the proof succeeds and its reversal fails.
