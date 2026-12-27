# Completing the fingerprint partition at empty forest sites

**27 December 2026 supplementary research note.** A short consequence of [marker-free full-core fingerprints](FULL-CORE-FINGERPRINT-MATCHING.md), under the same hypotheses for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The general problem remains open; self-audited, not independently reviewed or formalized. Priority not asserted.

## 1. The empty class is recovered by complementing a multiset

For every ordinary card P, compute

$$
L_P=\frac{\phi_P}{\phi_G},\qquad
T_P=\sqrt{L_P(C_G-C_P)}
$$

with the unique rational square root asymptotic to 1/z at infinity. These are exactly the diagonal resolvent entry and the all-ones resolvent entry at the deleted vertex, by the cofactor and coronal block identities in the preceding note. The choice of square root is fixed, and no assignment of a label to P is necessary. We emphasize that the general untyped fingerprint multiset is classical resolvent information; the use below of typed slices is the additional ingredient.

Let b0=|B|, the maximum size of the raw 2-core of the ordinary cards. There is an exterior vertex, so an exterior deletion preserves B: the original core survives and no extra core vertices can be created by deletion. Deleting a core vertex gives a 2-core contained in B minus that vertex (every subgraph of minimum degree at least two in G-x also has minimum degree at least two in G). Hence the card has raw core size less than b0 if and only if its deleted vertex was in B. Both the maximum b0 and the selected card multiset are deck data. This uses the raw whole 2-core, not an arbitrarily chosen largest connected component.

Applying the two displayed formulas to the selected cards gives the full multiset of fingerprint pairs at ALL core vertices, counted once per literal vertex. From the preceding marker-free pruning lemma we already have the submultiset for each nonempty forest type, with multiplicities divided by the appropriate pruning multiplicity. Subtract their multiset union from the full core multiset. The result is exactly the fingerprint multiset for the empty forest type. Shared fingerprints between types cause no difficulty: subtraction is of multiplicities, not of sets.

Thus the deck determines the joint multiset of whole forest type and rooted generalized spectral fingerprint of every core vertex, including sites with no attached vertices.

## 2. Remove the missing root for any type

With the same clean deletion card, use the previous definitions of D, F, R,U,s,V. Subtract one occurrence of (1/s,V) from the fingerprint multiset for type F, now also when F is empty. The quotient identities guarantee its occurrence even if many other vertices have an identical fingerprint.

Consequently the exact equations

$$
L_x=R_{xx}+(Rb)_x^2/s,\qquad
T_x=U_x+V(Rb)_x
$$

and the capacitated compatibility graph of the previous note apply to **every surviving forest type**, including the empty type. Correspondingly both the response sums and sums of response squares are known for every type directly. For a type whose compatibility graph is a forest, or which contains at most two distinct base fingerprint classes, every class's response multiset is known. The earlier four-cycle exclusion and leading binary Laurent coefficient tests apply unchanged, since they did not require nonempty forests in the algebra.

**Complete-cover conditional reconstruction criterion.** Suppose every surviving type, now including empty, has a unique compatible allocation (a sufficient condition is at most two base spectral classes in each type). Let b be one compatible graph completion and suppose the constant real span of Laurent coefficient vectors of Rb and U is the entire coordinate space on the surviving core. For any ordinary deck mate with mask c, equality of all class response multisets provides a permutation P preserving each forest type and base fingerprint class with Rc=P Rb. Leading Laurent coefficients yield c=P b. The commutation identities from [grouped spectral probes](GROUPED-SPECTRAL-PRUNING-PROBES.md) give (AP-PA)Rb=(AP-PA)U=0, hence AP=PA by the span assumption. P acts by an actual forest-type-preserving core automorphism and extends to an isomorphism of the full graphs. The alternative sufficient condition that all allowed class permutations already act by decorated-core automorphisms likewise remains valid. These criteria no longer require all sites to have attached exterior vertices.

In particular, whenever forced singleton classes (from any type, even empty) zero-force the surviving core, the clean-card argument proves reconstruction without needing the full response-span condition. All these are sufficient tests; not every graph satisfies them.

## 3. Audit and attribution

The core deletion test relies on monotonicity of the 2-core under taking induced subgraphs and on the existence of an exterior deletion. It does not assume core deletion leaves the remaining core connected or clean. Only the separately selected completion card needs the clean hypothesis. The order criterion partitions card occurrences, so equality of card isomorphism types across different deletion vertices cannot invalidate it. Subtract full pairs (not separate marginal fingerprints) with their multiplicities. The removed-root fingerprint is known from s,V even if the restored root has no forest. No new leaf-pruning operation on the empty forest is alleged. The final argument requires all type-class allocations forced and then a span or automorphism condition; response multiset equality alone does not prove graph isomorphism.

Prior art: rooted generalized cospectrality in [Wang–Wen–Guo 2025, Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) supplies the standard rooted spectral context; classical characteristic-polynomial reconstruction supplies the full generalized spectrum. Same-day direct primary-source searches recorded in the preceding fingerprint note did not establish novelty or an earlier general resolution. This is a scope extension of the marker-free completion method, not a standalone novelty claim for standard resolvent identities, nor a solution of Kelly–Ulam.
