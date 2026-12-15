# Kelly–Ulam: exact motif costs for several sign constraints

**2026-12-15.** Restricted result for the [pair-orientation construction](PAIR-ORIENTATION-CODES.md), extending its [single-sign motif threshold](SIGN-MOTIF-THRESHOLD.md). Written proof and self-audit only; no general solution, independent review, formal verification or priority claim.

## 1. Exact threshold per syndrome character

Take the sign construction with m paired slots and r selectors. In each slot i there are r marker triples, one per channel j. Endpoint b meets marker b in every channel. A center q_s is indexed by a tuple of all permutations in the corresponding copies of S_3; its color-(i,j,l) connector joins q_s to its channel marker s_(i,j)(l). Its syndrome is the sum over i of T_i times its r signs in that slot. Selector v_l meets this center exactly when syndrome coordinate l is zero. The matrices T_i are invertible over F_2, and the full-row-rank orientation syndrome matrix M has columns T_i times the all-ones vector. All roles are colored as in the earlier construction.

For a nonzero u in F_2^r, the character of an orientation x is (-1)^(u dot Mx). The smallest order of a colored induced motif count with a nonzero coefficient at this character is exactly

    K(u) = 2 + wt(u) + 2m + 4 sum_i wt(T_i^transpose u).

The two constant vertices are a and a center. Every selector in the support of u is needed. Both endpoints of every slot are needed, and every active channel of that slot requires two markers and two connector inputs. The proof of attainability gives an explicit linear combination of motifs of order K(u) equal to a nonzero constant times the character. No smaller motif can carry that character.

## 2. Lower bound: which sign changes are invisible on a selected subset

Partition selected vertex subsets by the presence of a, the exact set J of selectors, number of centers, endpoint and marker counts for each slot and channel, and number of connectors of each input color. Other fixed anchor choices can be kept fixed within the stratum. If a or every center is absent, the count for that stratum is constant: deleting a erases its variable edges, and with no center one can independently swap the endpoints and the corresponding marker outputs while preserving the selector's relations on the subset.

Otherwise call a channel (i,j) **locked** in this stratum if both endpoints of its slot, at least two of its markers, and at least two distinct connector input colors are present. Compare orientation x to x+delta using the following relabeling of selected vertices:

- Swap the selected endpoints in slot i according to delta_i.
- In each channel choose an output permutation tau and an input permutation rho. Send markers by tau and rename the coordinate permutation s of each selected center by s -> tau s rho. Rename selected connectors to the transformed center with their input color unchanged. Insist rho fix every connector input present. Then these connector incidences and nonincidences are all preserved.
- In a locked channel choose tau=(0 1)^delta_i and rho the identity; the resulting shift in the channel sign is delta_i. In a free channel its sign shift may be chosen arbitrarily. If fewer than two connector inputs occur, rho's sign is free. If fewer than two markers or fewer than two endpoints occur, tau's sign is free: map the one displayed distinguished marker or the one displayed endpoint's marker as required, leaving a choice of both signs on the unspecified output positions. The remaining case with no marker or no endpoint is unrestricted on the irrelevant outputs.

The map sends every selected set to the same stratum. To see it is bijective, fix the desired shifts for the stratum and delta. Whenever only one marker location or one endpoint location has been specified, the output permutation with given sign between those locations is unique, and the reverse sends it back using the inverse. When no constraint applies, choose identity or a fixed transposition as required. For rho use identity or a prescribed transposition of unused inputs. These choices have the inverse rule on the target subset. All other fixed anchor incidences are untouched.

Let W be the span in F_2^J of (T_i e_j) restricted to J over the free channels. Let b_i be the sum in F_2^J of those columns for the locked channels of slot i. If the sum of b_i delta_i belongs to W, the free signs can cancel it. The relabeling then has zero syndrome shift on J, so it preserves all displayed selector-to-center edges and nonedges. Thus the stratum count is constant under a subspace of orientation shifts, namely the kernel of the map delta -> sum_i b_i delta_i modulo W.

A nonzero Fourier coefficient of the stratum must annihilate that kernel. Every such frequency arises by applying a linear functional on F_2^J/W to this map: a functional on the image extends to the ambient quotient. Represent it by a vector u supported on J that annihilates W. For any free channel, u dot T_i e_j is zero. Hence its resulting frequency on x is exactly M^transpose u. By full row rank of M, a prescribed frequency M^transpose u specifies u uniquely. In any contributing stratum all channels in the support of T_i^transpose u must therefore be locked. Invertibility of T_i makes this support nonempty in every slot for u nonzero. Count the vertices required by this statement: a, at least one center, the support selectors of u, both endpoints per slot, and two markers and two inputs per active channel. Below K(u) no stratum can contribute the frequency, so neither can a total motif count.

## 3. Matching witness

Fix u and take a, one center, the selectors in the support of u, both endpoints per slot, and in each active channel its two markers 0 and 1 and its two connectors of input colors 0 and 1. In every active channel require the input-0 connector to meet the marker attached to the endpoint adjacent to a, and the input-1 connector to meet the other selected marker. Keep all other induced adjacencies as in the template. For each possible syndrome vector b on the selected selectors, make one colored motif F_b by making its center adjacent precisely to the displayed selectors with b_l=0.

In G_x the selected endpoints and two markers in each active channel are forced. The chosen center must have s(0)=x_i and s(1)=1-x_i in those channels; this forces that channel's permutation to have sign x_i. Inactive channels may use any of the six permutations. Each choice gives one center and one selected vertex subset, and determines exactly one b. Sum the induced-copy counts of F_b with coefficient (-1)^(u dot b), interpreting u and b on the selected support. All inactive-channel signs disappear from this scalar product by choice of active channels. Each center therefore contributes exactly (-1)^(u dot Mx), and the sum is 6 to the number of inactive channels times that character. This proves attainability. A linear combination with nonzero Fourier coefficient ensures that at least one of its constituent motifs has one.

In particular, for any two distinct syndromes s,t the minimum order of a colored motif distinguishing them is min K(u) over the u with u dot (s+t)=1. The upper bound follows by the pure-character combination just built, and the lower follows because every lower-order motif has all its Fourier support on characters taking equal values at s and t. The same argument works for distinguishing two signed mixtures: minimize K(u) over the frequencies where their aggregate Fourier coefficients differ, with constant counts already set aside.

## 4. Ordinary encoding

For m>=2 (and 1<=r<=m), put t=ceil(log2(3mr+1)). Use four disjoint t-vertex anchor pools for endpoints, markers, connectors, and selectors, with a singleton center anchor and the separately reserved a. Assign each old color a distinct nonempty subset of its pool. Use a rigid complementary three-armed tree on 4t+2 vertices for A and take a at the long tip. The underlying outside graph is triangle-free. Two adjacent outside vertices have disjoint tags except for the endpoints in a paired slot, so each outside vertex lies on at most binom(t+1,2)+t triangles. Every A vertex has more A-only triangles than this even on a card. This is the same forest count as before: among 4t-3 surviving A-neighbors, at most 4t-4 pairs are nonedges.

The lower-bound relabelings preserve all old roles and fix the anchor, so the ordinary motif coefficients satisfy the same lower bound. For an upper bound, include all of A in each witness F_b. The triangle threshold identifies the whole A inside any occurrence, after which rigidity identifies all role tags. This increases the witness order by 4t+1. Hence each colored frequency threshold has an ordinary lower bound K(u) and ordinary upper bound K(u)+4t+1 in this encoding. The ordinary upper bound is not claimed exact.

## Audit and source context

- Left output and right input permutations are composed in the stated order. Connector color preservation requires rho to fix all selected inputs, but does not require it to fix inputs absent from the subset.
- The free-channel linear span uses only the displayed selectors. Coordinates of the syndrome shift at absent selectors do not affect the motif. Invertibility of each T_i, separate from full row rank of M, ensures the cost includes both endpoints in every slot.
- The signed witness sum is over different exact patterns of selector edges. Since selector roles are named, the patterns are distinct and count induced vertex subsets without an embedding factorial.
- [Cai–Fürer–Immerman](https://doi.org/10.1007/BF01305232), [Dell–Grohe–Rattan](https://arxiv.org/abs/1802.08876) and [Dufresne et al.](https://arxiv.org/html/2604.16567v1) give prior contexts for sign constraints, graph counting indistinguishability and invariants. This calculation concerns one explicit family; it is not a statement of novelty over general counting techniques or of an unrestricted reconstruction resolution.

**Next test.** Seek structural conditions on an actual recovered ordinary card that force a low-cost distinguishing character, without assuming a prescribed selector gadget.
