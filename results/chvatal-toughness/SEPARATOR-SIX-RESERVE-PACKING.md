# A six-reserve cut packing for terminal separator parts

This is a supporting proof in the [consolidated six-reserve theorem](SEPARATOR-SIX-RESERVE-FULL-CLOSURE.md). Statements below retain their original hypotheses and record intermediate bounds.

**Scope.** Structural partial theorem for the balanced complete-interface slot model of Chvátal’s toughness conjecture. No unrestricted graph resolution, independent review, or priority claim. Written supporting result.

Let t be the proper Hall reserve and D the post-singleton-removal incidence excess, the sum of actual physical ranks minus two. At the terminal binary partition all crossing slots have projected rank at least three. Fix an ordinary one-incidence Hall matching, so the outgoing gates of each nonempty proper label family count at least t by Hall on its complement.

## Cut packing inequality

For five terminal parts A,B,C,D0,E put L=A∪B and R=D0∪E. Let M count physical actual-rank-three slots seeing both wings. Then **D+M≥6t**.

Demand six reserve charges: one outgoing reserve on each individual outer part A,B,D0,E, and one incoming reserve on each whole wing L,R. A slot owned in an outer part supplies at most one individual-owner charge and at most one opposite-wing charge. A center-owned slot supplies no individual-owner charge and at most two wing charges. Thus the maximum charge is two and any slot charged twice sees both wings. A rank-at-least-four slot pays for two via its excess. A rank-three slot contributes one to D, and its contribution to M pays its possible second charge. Slots confined within a part supply none. Sum the six reserve lower bounds.

If the only projected triples are two overlapping types ABC and CD0E, then D≥6t: an actual-rank-three slot projecting to three parts has its three labels in distinct parts and cannot see both wings in either of these two types. Thus the previously analyzed double-ternary branch is impossible at D<6t. Its separate matching theorem remains meaningful at higher excess.

## Below six reserves, one ternary operation suffices

Suppose t≥5 and D≤6t−1. There are at most five terminal parts because c parts own at least ct distinct crossing slots and each contributes at least one to D. Four parts have at least 4t crossing slots. If no projected triple repeats three times, at most eight crossing slots project to rank three, giving D≥8t−8>6t−1. Merge a repeated triple, then finish by the binary bridge between the two remaining parts.

For five parts there are at least 5t crossing slots, at most t−1 with actual rank ≥4. Hence at least 4t+1 project to exact triples, and one of the ten possible types T repeats thrice. If merging T exposes a binary pair, take it and finish by the final binary bridge. Otherwise every link not confined to T sees both omitted parts x,y and T: a slot seeing only one omitted part and T would expose a binary pair. There are at least 3t such links by outgoing reserve on T,{x},{y}, so at least 2t+1 are actual rank-three slots with types {x,y,z}. Some such type T' repeats thrice. If another link triple occurs, merging T' exposes that other triple as a binary pair. If none occurs, exactly the two overlapping projected triple types T,T' occur, and the cut packing gives D≥6t, a contradiction.

Consequently at **q≤2t, t≥5**, D≤6t−1 suffices for connected realization without restrictions on terminal sizes or internal profile shapes. For c≤3 use the [three-part theorem](SEPARATOR-THREE-TERMINAL-PARTS.md); otherwise the sequence uses q whole-profile splits at most, and doubled Hall fills them. At **q=2t+1**, the same D bound suffices when all terminal parts are nonsingletons: both last sides of the successful sequence are nonsingletons, and the [one-ternary last bridge theorem](SEPARATOR-ONE-TERNARY-MERGE.md) applies. More generally this applies whenever the obtained one-ternary sequence has two nonsingleton last sides. The remaining exact-width difficulty at this excess is a singleton last side, not unavoidable multiple ternary mergers.

Hall and flexible split-seat matching are credited in the linked sources; the new part is the two whole-wing charges in addition to four individual owner charges, and the resulting one-ternary reduction. This is a structural separator theorem, not a result about arbitrary t-tough graphs.

## A two-singleton star repair using different sponsors

At full width q=2t+1 suppose the five terminal parts are three nonsingletons A,B,C and two singleton labels x,y. Let H count crossing slots of actual rank at least four, G count actual rank-three crossing slots seeing both singletons, and K count crossing slots seeing neither singleton. If
```text
H+G ≤ t−2,     K ≤ t−1,
```
there is a connected realization. The K bound may be replaced by K≤2t−1 when each nonsingleton part has at least three labels. This is a separate terminal-profile certificate, also pertinent at D≥6t.

Call an actual rank-three slot **sponsored** by x or y if it sees just that singleton and two nonsingleton parts. Each terminal part sees at least 2t crossing slots (subtract its maximum confined slots p(part)−t from its Hall count p(part)+t). Each singleton thus sees a sponsored slot of its own, and each nonsingleton part is touched by some sponsored slot: the exceptions H+G+K are fewer than 2t in the stated regime, except possibly under the relaxed K bound. Under that relaxation **add** the explicit condition that every nonsingleton part is touched by a sponsored slot. In either case the projected sponsored edges on A,B,C meet all three labels, and there is a choice of two distinct projected pairs forming a tree with different sponsors: if no pair with one sponsor differs from a pair with the other, the union could cover only two labels.

For each chosen backbone slot drop its singleton eligibility and split between its two nonsingleton parts. Add one further sponsored slot for each singleton, using its entire profile split at the singleton versus the nonsingleton parts. Along with the internal robust binary slots there are q−1 restrictions. They ensure connectivity for every allowed endpoint choice. Whole splits lose at most one seat, and only the two backbone slots can lose two, each only when its own sponsor lies in the cut. Hence nontight cuts and cuts omitting both singletons are safe.

For a tight family I including both singletons to violate Hall, at most one internal split can fail to lose a seat (two extra losses available). Its complement must therefore meet at least two nonsingleton parts, or all three if every part has at least three labels: exhausting a part makes all its internal slots lose zero. For each part B with B minus I nonempty its outgoing reserve yields t slots owned there seeing outside B minus I. Any such slot not seeing I must be a crossing slot avoiding both singletons. Their owners are in distinct parts. Thus surplus s(I) is at least 2t−K (respectively 3t−K), strictly above t, a contradiction.

For tight I containing exactly singleton x, a violation requires every internal slot to lose one seat, since only the x-backbone slot can lose two. Consider all tight sets containing x, not y, and losing at every internal slot. They have a least member by intersection: all meet at x and unions omit y, so tight coverage identity preserves visibility on all internal slots and their shared profile hits. If the family is nonempty, its least member I_x has nonempty nonsingleton part. Tightness and reserve imply at least t slots seeing both {x} and I_x minus {x}. At most H+G≤t−2 are not sponsored by x. Use one of the at least two sponsored choices other than the selected x-backbone slot as the attached x-slot. These two seats both see I_x and every larger such family, protecting them against the potential extra loss. If there are no such cuts choose any other sponsored slot for x (there are at least 2t−H−G). Do the same for y. Slots with different sponsors are automatically distinct. This fixes the choices and proves Hall for all remaining cuts.
