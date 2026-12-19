# Kelly–Ulam: abelian ambiguity in nonabelian coset row decks

**2026-12-15.** Restricted regular-action skeletons; written proof and self-audit only. No general Kelly–Ulam resolution, full-deck counterexample, independent review, or priority claim. The three-factor group-theoretic abelian phenomenon has explicit prior art below.

## The obstruction from three or more views

Let G be the direct product of finite coordinate groups G_i, and embed each G_i as its supported coordinate subgroup. Let K be any subgroup of G, not necessarily normal. The labelled row law of the parent word x is uniform on the left coset xK (the coordinate symbols are acted on by right multiplication). Suppose the deletion laws outside each coordinate in a set I of at least **three** distinct indices are observed. Put

    P = intersection over i in I of K G_i,
    N_i = P intersect G_i,       A_i = K intersect G_i     (i in I),
    N = product over i in I of N_i,
    L = K intersect N.

The indistinguishable full cosets are precisely the left cosets inside xP. The group L is normal in P, and **Q=N/L is abelian**. For each tested i the induced map N_i/A_i to Q is an isomorphism. The group Q acts freely and transitively on the indistinguishable cosets after identifying xP with P by left multiplication by x inverse. In particular the number of such cosets is |Q| and is independent of the parent x. Also P/L is the internal semidirect product of Q and K/L; one must not treat P/K as a quotient group in general.

This is an obstruction theorem for regular-action product coordinates, not a claim about arbitrary skeleton actions with row permutations or nonregular row alphabets.

### Proof

Projection of a uniform left coset is uniform on the projected coset because all fibers have the same cardinality. Two parent cosets agree after deleting i exactly when x inverse times y belongs to K G_i, the preimage of the projected K. Each K G_i is a subgroup since G_i is normal in G. Thus the intersection P is the exact criterion for all the selected laws.

For any tested i, P=K N_i: an element of P can be written k g_i because P is contained in K G_i, and the correction g_i belongs to P since both the element and k do. Also N_i is normal in P, as an intersection with a normal coordinate factor. The subgroup A_i is normal in P: for any other tested j, write P=K N_j; K normalizes its intersection with G_i, and N_j centralizes G_i. Thus the product A of the A_i is normal in P and lies in K.

Fix a tested i and two distinct other tested indices j,k. For any a,b in N_i, use P=K N_j and P=K N_k to choose a correction c in N_j and a correction d in N_k so that ac and bd lie in K. Their commutator is the commutator of a and b, because the corrections are supported in disjoint factors, all commuting with G_i. This commutator belongs to K intersect G_i=A_i. Hence N_i/A_i is abelian. Since the different N_i commute, N/A is abelian. Consequently L is normal in N (it contains A); it is also normal in K because N is normal in P. Since P=N K, it is normal in P.

The map N_i to N/L is surjective: for n in N, the equality P=N_i K writes n as n_i times an element of K that must also lie in N. Its kernel is A_i. In P/L the subgroups N/L and K/L have trivial intersection and product P/L, proving the semidirect description. Finally N acts transitively by left multiplication on the left K-cosets in P, with stabilizer L at K; since N/L is abelian and all these stabilizers coincide, the induced action of Q is free.

### Consequences and sharpness

- The ambiguity is a common abelian normal section of the coordinate projections of K at all tested rows: N_i and A_i are both normal in the coordinate projection of P, which equals that of K because P=K N_j for j distinct from i. Its order divides the order of every tested coordinate group. If even one tested projected group has no nontrivial abelian normal section, the packet reconstructs the coset. In particular that holds if one projected group is nonabelian simple. It also holds if the orders of the tested coordinate groups have greatest common divisor one.
- The same theorem applies if three or more pairwise disjoint row blocks are deleted, with each block viewed as one product factor. Unselected factors can remain in the ambient product.
- Every finite abelian group Q, with any action of a finite group J, can occur. Use the same coordinate group Q semidirect J in m>=3 positions. Take K to be all tuples with a common J-component and with the Q-components summing to zero. The subgroup P is all tuples with a common J-component: any one omission can always be completed to enforce zero sum, and observing all omissions forces the common J-component. The defect is Q with the given conjugation action of J. When the action is nontrivial K is not normal in P. The three-factor version of this construction is [Neuen–Schweitzer, Example 3.4](https://arxiv.org/pdf/1607.03444), and the extension here uses the same zero-sum condition for m factors.
- Only two views need not give an abelian defect. With two identical nonabelian factors take K diagonal and observe both single-coordinate projections. Then P is the full product and each coordinate correction group is the complete nonabelian group, with trivial intersection with K. The third supported correction is essential to the commutator proof.

## Colored graph realization and an opposite-side readout

Extend the [linear-code scaffold](LINEAR-CODE-ROW-DECKS.md). Use the same color-named H edges b_i t_i. On R give each coordinate i paired color classes U_i and V_i indexed by G_i, with a direct matching of equal indices. For each chosen generator delta of G_i, use a separate color of intermediate vertices joining U_(i,a) to V_(i,delta a). A color-preserving endpoint permutation pi must satisfy pi(delta a)=delta pi(a); hence it is right multiplication by pi(1). Left offsets, rather than right offsets, are intentional. Each consistent right multiplication does extend over the matching and offsets.

For every tuple z in K add two twin vertices of a common extra check color, each with neighborhood consisting of the endpoints U_(i,z_i). A right multiplication p across coordinates preserves the complete check family exactly when Kp=K, which is equivalent to p in K. Thus the endpoint action of the erased skeleton is exactly K. Add the variable edges b_i–U_(i,x_i). This makes the word orbit precisely the left coset xK, with any auxiliary twin permutations acting trivially on these variable attachments.

Deleting a row b_i leaves the entire R skeleton, and the surviving named H scaffold identifies the remaining rows. The projected coset therefore describes exactly its card isomorphism class, by the same extraction as for linear codes. In the complete row packet each row must have its original form of one edge to U_i in every same-packet candidate, because the support condition for that row is exposed whenever a different row is deleted.

Deleting one check vertex leaves the endpoint scaffold, all parent rows, and at least one check tuple z (there are two copies even when K is trivial). Read the product x z inverse, coordinate by coordinate, from this card. It is invariant under common right translation of x and z in their coordinate charts. Since z belongs to K in the model chart, its left coset is exactly xK. Thus **one check-deletion card recovers the full parent coset** in this family, irrespective of the defect size and without assuming a lift of check-deleted isomorphisms.

## Attribution and boundaries

- [Bauer, Sen and Zvengrowski](https://doi.org/10.1515/tmmp-2015-0039) give a generalized Goursat lemma. [Neuen and Schweitzer](https://arxiv.org/abs/1607.03444), especially Lemma 3.3 and Example 3.4, explicitly identify abelian three-way dependencies and use this commutator mechanism and semidirect construction in the three-factor case. Those ingredients are not claimed as new. The present checkpoint packages the arbitrary selected-view coset closure, its action on indistinguishable parents, and its graph realization/one-card repair. Exact priority for this application is unverified.
- This theorem neither rules out row-packet ambiguity outside regular product actions nor generates a complete-deck counterexample. The check family itself supplies extra information.
- Next gate: determine what survives for product actions on coset alphabets with nontrivial point stabilizers, where the forgetful condition may involve double cosets rather than the single subgroup products used here.
